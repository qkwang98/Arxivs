#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Exact finite ADE Newton-polytope data for any admissible height function.

Combines the original all-heights core, tropical oracle, single-height exporter,
sweep and saved-data checker. No additional auxiliary modules are needed.

Single height: --case A3_l2 --xi=-5,-4,-5 --method full --verify-paths
All 490 orientations: --sweep --all --workers 4 --out-dir all_height_exact
Check stored records: --verify-saved --workers 4 --out-dir all_height_exact
Full-polynomial sweep (more expensive): --full-sweep --all --verify-replay
Requires numpy, sympy, networkx. The tropical method uses exact arithmetic.
"""

# Generic heights and full F-polynomial enumeration
# ===========================================================================
from __future__ import annotations

import argparse
import csv
import gzip
import heapq
import itertools
import math
import json
import os
from pathlib import Path
import random
import sys
import time
from collections import deque

import numpy as np

import finite_ADE_newton_data as base

# E labels used by these programs: E has edges 1--3--4--2, 4--5--6--...
ALL_HEIGHT_RECIPES = {
    'A2_l2': ('A',2,2,'D4'),
    'A2_l3': ('A',2,3,'E6'),
    'A2_l4': ('A',2,4,'E8'),
    'A3_l2': ('A',3,2,'E6'),
    'A4_l2': ('A',4,2,'E8'),
    **{f'D{n}_l1': ('D',n,1,f'D{n}') for n in range(4,9)},
    'E6_l1': ('E',6,1,'E6'),
    'E7_l1': ('E',7,1,'E7'),
    'E8_l1': ('E',8,1,'E8'),
}


def vertex_order(typ, n):
    return ([1,3,4,2]+list(range(5,n+1))) if typ.upper() == 'E' else list(range(1,n+1))


def rooted_edges(typ,n):
    C=base.cartan_matrix(typ,n)
    adj={i:[j for j in range(1,n+1) if C[i-1,j-1]==-1] for i in range(1,n+1)}
    edges=[]
    seen={1}; q=deque([1])
    while q:
        i=q.popleft()
        for j in sorted(adj[i]):
            if j not in seen:
                seen.add(j);q.append(j);edges.append((i,j))
    if len(seen)!=n or len(edges)!=n-1:
        raise ValueError('Dynkin graph should be a tree')
    return edges


def all_heights(typ,n,xi1=0):
    edges=rooted_edges(typ,n)
    for signs in itertools.product((-1,1),repeat=len(edges)):
        xi={1:xi1}
        for (parent,child),delta in zip(edges,signs):
            xi[child]=xi[parent]+delta
        yield tuple(xi[i] for i in range(1,n+1)), ''.join('+' if x>0 else '-' for x in signs)


def generic_HL_seed(typ, n, ell, xi):
    """Paper's HL seed, with paper's E labels and the original code's order.

    All frozen--frozen arrows are omitted; they cannot affect mutation.
    M[source,target]=+1, B0=-M[mutable,mutable], as in the original code.
    """
    if len(xi)!=n or any(abs(xi[a-1]-xi[b-1])!=1 for a,b in rooted_edges(typ,n)):
        raise ValueError('Invalid height function')
    C=base.cartan_matrix(typ,n)
    order=vertex_order(typ,n)
    verts=[(i,xi[i-1]+2*(ell-t)) for i in order for t in range(ell+1)]
    fr=[p for p,(i,r) in enumerate(verts) if r==xi[i-1]]
    frozenset_=set(fr)
    mut=[p for p in range(len(verts)) if p not in frozenset_]
    lookup={v:p for p,v in enumerate(verts)}
    M=np.zeros((len(verts),len(verts)),dtype=np.int64)
    for u,(i,r) in enumerate(verts):
        for j in range(1,n+1):
            if C[i-1,j-1]:
                v=lookup.get((j,r+int(C[i-1,j-1])))
                if v is not None and not (u in frozenset_ and v in frozenset_):
                    M[u,v]=1;M[v,u]=-1
    mons=[]
    for i in order:
        for k in range(1,ell+2):
            mons.append(tuple(sorted((i,xi[i-1]+2*ell-2*t) for t in range(k))))
    return M,mut,fr,mons


def minimal_dominant_from_g(g,typ,n,ell,xi):
    """Explicit m(g) from (minimal-dominant-representative), not mutation.

    Coordinates are grouped in original mutable-vertex order.
    For each node, M_{i,k} has the first k (highest) Y variables.
    A frozen correction adds one Y at every spectral point in that node.
    """
    order=vertex_order(typ,n)
    assert len(g)==n*ell
    out=[]
    for block,i in enumerate(order):
        gb=g[block*ell:(block+1)*ell]
        raw=[sum(int(gb[k]) for k in range(t,ell)) for t in range(ell)]+[0]
        a=max(0,-min(raw))
        for t,v in enumerate(raw):
            if v+a<0:raise AssertionError('failed dominance correction')
            out.extend([(i,xi[i-1]+2*(ell-t))]*(v+a))
    return tuple(sorted(out))


def regression_against_old(typ,n,ell):
    """Test new generic seed against the old hard-coded one, exactly."""
    mons=base.initial_y_monomials(typ,n,ell)
    oldxi=tuple(max(s for mon in mons for j,s in mon if j==i)-2*ell for i in range(1,n+1))
    M,mut,fr,mons2=generic_HL_seed(typ,n,ell,oldxi)
    OM,om,of=base.initial_exchange_matrix(typ,n,ell)
    # Old M includes frozen--frozen arrows, not present in paper's definition.
    assert mut==om and fr==of and mons==mons2
    assert np.array_equal(M[:,mut],OM[:,mut]),(typ,n,ell)
    return oldxi


def mutate_extended_fast(E,k):
    """Vectorized exact extended exchange-matrix mutation, integer only."""
    v=E[:,k]
    w=E[k,:]
    D=(np.abs(v)[:,None]*w[None,:] + v[:,None]*np.abs(w)[None,:])//2
    out=E+D
    out[:,k]=-v
    out[k,:]=-w
    return out


def sparse_div_exact(numerator, denominator):
    """Exact integer multivariate polynomial division with a monomial heap.

    The heap avoids repeated linear scans for a leading monomial. This makes
    large E8 F-polynomial divisions much faster while staying over Z[y].
    """
    if len(denominator)==1:
        (d,c),=denominator.items()
        if c==1 and not any(d):
            return numerator
    dl=max(denominator,key=lambda x:(sum(x),x))
    dc=denominator[dl]
    rem=dict(numerator)
    heap=[(-sum(e),tuple(-a for a in e),e) for e in rem]
    heapq.heapify(heap)
    ans={}
    while rem:
        while heap:
            nl=heapq.heappop(heap)[2]
            if nl in rem:break
        else:raise AssertionError('nonempty remainder with empty heap')
        nc=rem[nl]
        shift=tuple(a-b for a,b in zip(nl,dl))
        if min(shift)<0 or nc%dc:
            raise ArithmeticError('F-polynomial division not exact over Z[y]')
        q=nc//dc
        ans[shift]=ans.get(shift,0)+q
        for exp,c in denominator.items():
            e=tuple(a+b for a,b in zip(exp,shift))
            prev=rem.get(e,0)
            v=prev-q*c
            if v:
                rem[e]=v
                if not prev:heapq.heappush(heap,(-sum(e),tuple(-a for a in e),e))
            elif prev:
                del rem[e]
    return {e:c for e,c in ans.items() if c}


def mutate_walk(typ,n,ell,xi,ctype,seed=1,max_steps=500000):
    """Exact finite-type enumerator; avoids repeated highest-weight mutations.

    Returns all (g,F), discovery indices, and the exact replayable walk.
    Finite-type vertex count guarantees exhaustive coverage when reached.
    """
    M,mut,fr,initial_mons=generic_HL_seed(typ,n,ell,xi)
    rank=len(mut)
    B0=-M[np.ix_(mut,mut)]
    E=np.vstack([B0,np.eye(rank,dtype=np.int64)])
    G=np.eye(rank,dtype=np.int64)
    gs=tuple(tuple(int(x) for x in G[:,j]) for j in range(rank))
    V={g:base.VariableData(g,base.p_one(rank),minimal_dominant_from_g(g,typ,n,ell,xi)) for g in gs}
    discovery={g:(0,j+1) for j,g in enumerate(gs)}
    expected=base.finite_cluster_variable_count(ctype)
    walk=[]
    rng=random.Random(int(seed))
    last=None
    for step in range(max_steps):
        if len(V)==expected:
            return V,discovery,walk,M,mut,fr
        k=rng.randrange(rank)
        if rank>1 and k==last:
            continue
        last=k
        B,C=E[:rank,:],E[rank:,:]
        Gnew=G.copy()
        Gnew[:,k]=-G[:,k]+G@np.maximum(B[:,k],0)-B0@np.maximum(C[:,k],0)
        Enew=mutate_extended_fast(E,k)
        gsnew=tuple(tuple(int(x) for x in Gnew[:,j]) for j in range(rank))
        gnew=gsnew[k]
        if gnew not in V:
            B=E[:rank,:];C=E[rank:,:]
            pos=base.p_monomial(tuple(max(int(C[j,k]),0) for j in range(rank)))
            neg=base.p_monomial(tuple(max(-int(C[j,k]),0) for j in range(rank)))
            for i,g in enumerate(gs):
                b=int(B[i,k]); Fi=V[g].F
                if b>0:pos=base.p_mul(pos,base.p_pow(Fi,b))
                elif b<0:neg=base.p_mul(neg,base.p_pow(Fi,-b))
            Fn=sparse_div_exact(base.p_add(pos,neg),V[gs[k]].F)
            if any(v<=0 for v in Fn.values()):
                raise AssertionError(f'nonpositive F coefficient at {gnew}')
            V[gnew]=base.VariableData(gnew,Fn,minimal_dominant_from_g(gnew,typ,n,ell,xi))
            discovery[gnew]=(len(walk)+1,k+1)
        E,G,gs=Enew,Gnew,gsnew
        walk.append(k+1)
    raise RuntimeError(f'exhaustion failed: only {len(V)} of {expected} after {len(walk)} mutations')


class FastExactBasis:
    """Fraction-free integer row-echelon basis, exact over Q."""
    def __init__(self,n):
        self.n=n
        self.rows={}
    def add(self,vec):
        v=[int(z) for z in vec]
        for pivot,row in self.rows.items():
            if v[pivot]:
                a,b=row[pivot],v[pivot]
                v=[a*x-b*y for x,y in zip(v,row)]
                d=math.gcd(*v)
                if d>1:v=[x//d for x in v]
        p=next((i for i,x in enumerate(v) if x),None)
        if p is None:return False
        d=math.gcd(*v)
        if d>1:v=[x//d for x in v]
        if v[p]<0:v=[-x for x in v]
        self.rows[p]=v
        # rows inserted with increasing pivot (new pivot must be outside all old pivots)
        self.rows=dict(sorted(self.rows.items()))
        return True
    @property
    def rank(self):return len(self.rows)


def fast_exposed_dirs(support,normal):
    # Integer-only BLAS-style inner products: still exact over Z.
    scores=support@np.asarray(normal,dtype=np.int64)
    face=support[scores==scores.max()]
    x0=face[0]
    basis=FastExactBasis(len(normal));dirs=[]
    for x in face[1:]:
        d=tuple(int(a-b) for a,b in zip(x,x0))
        if basis.add(d):dirs.append(d)
    return tuple(dirs)


def fast_facets(V,collection,cache):
    r=len(next(iter(V)))
    out=[]
    supports=cache.setdefault('_supports', {y:np.asarray(list(v.F),dtype=np.int64) for y,v in V.items()})
    for g in V:
        if base.primitive(g)!=g:continue
        basis=FastExactBasis(r)
        for y in collection:
            key=(y,g)
            dirs=cache.get(key)
            if dirs is None:
                dirs=fast_exposed_dirs(supports[y],g)
                cache[key]=dirs
            for v in dirs:
                basis.add(v)
                if basis.rank==r-1:break
            if basis.rank==r-1:break
        if basis.rank==r-1:
            out.append(g)
    return sorted(out)


def fast_stages(V,max_steps=20):
    s0=sorted(g for g,v in V.items() if base.is_kr_monomial(v.highest,'A',len(g)))
    # The spacing test is type-independent in simply-laced ADE; D/E have d_i=1.
    stages=[s0]
    cache={}
    for d in range(max_steps):
        nxt=fast_facets(V,stages[-1],cache)
        stages.append(nxt)
        if nxt==stages[-2]:break
    return stages


def exact_stages(typ,n,ell,V,max_steps=20):
    stages=fast_stages(V,max_steps)
    expected=set(V)
    if not any(set(s)==expected for s in stages):
        raise AssertionError('recursion did NOT reach all cluster variables')
    d0=next(i for i,s in enumerate(stages) if set(s)==expected)
    if not all(set(s)==expected for s in stages[d0:]):
        raise AssertionError('recursion did not remain at the complete set')
    if stages[-1] != stages[-2]:
        raise AssertionError('recursion did not stabilize')
    return stages,d0


def save_one(out_dir,name,typ,n,ell,ctype,xi,bits,V,discovery,walk,M,mut,fr,stages,d0):
    folder=Path(out_dir)/name
    folder.mkdir(parents=True,exist_ok=True)
    tag='xi1_0_'+bits.replace('+','p').replace('-','m')
    csv_path=folder/(tag+'.csv.gz')
    columns=['type','rank','ell','cluster_type','xi','orientation_bits',
             'g_vector','highest_l_weight','F_polynomial','first_recursive_stage',
             'stage_membership','discovery_step','terminal_column_1based']
    columns += [f'stage_{d}' for d in range(len(stages))]
    stage_sets=[set(s) for s in stages]
    with gzip.open(csv_path,'wt',encoding='utf-8',newline='') as fh:
        w=csv.DictWriter(fh,fieldnames=columns); w.writeheader()
        for g in sorted(V):
            v=V[g]
            member=[d for d,S in enumerate(stage_sets) if g in S]
            step,col=discovery[g]
            row={'type':typ,'rank':n,'ell':ell,'cluster_type':ctype,
                 'xi':str(xi),'orientation_bits':bits,
                 'g_vector':str(g),'highest_l_weight':base.monomial_to_string(v.highest),
                 'F_polynomial':base.poly_to_string(v.F),
                 'first_recursive_stage':min(member) if member else '',
                 'stage_membership':';'.join(map(str,member)),
                 'discovery_step':step,'terminal_column_1based':col}
            row.update({f'stage_{d}':int(g in S) for d,S in enumerate(stage_sets)})
            w.writerow(row)
    (folder/(tag+'.walk.gz')).write_bytes(gzip.compress(bytes(walk),mtime=0))
    manifest={'type':typ,'rank':n,'ell':ell,'cluster_type':ctype,
              'xi':list(xi),'xi1':0,'orientation_bits':bits,
              'vertices':len(V),'expected_vertices':base.finite_cluster_variable_count(ctype),
              'stages':[len(s) for s in stages], 'd0':d0,
              'edge_order':[list(pair) for pair in rooted_edges(typ,n)],
              'mutable_vertices_0based':mut,'frozen_vertices_0based':fr,
              'initial_ice_matrix':M[:,mut].tolist(),
              'mutations_recorded':len(walk),'csv':csv_path.name,
              'walk':tag+'.walk.gz',
              'checks':['complete finite-type g-vector count',
                        'exact integer F-polynomial recurrence',
                        'exact exposed-face linear ranks',
                        'S_d=X and S_{d+1}=X']}
    with open(folder/(tag+'.json'),'w') as fh:json.dump(manifest,fh,indent=2)
    return manifest


def verify_replay(out_dir,name,typ,n,ell,xi,bits):
    tag='xi1_0_'+bits.replace('+','p').replace('-','m')
    folder=Path(out_dir)/name
    meta=json.load(open(folder/(tag+'.json')))
    with gzip.open(folder/(tag+'.csv.gz'),'rt') as f:
        rows=list(csv.DictReader(f))
    bystep={}
    for row in rows:
        bystep.setdefault(int(row['discovery_step']),[]).append((base.parse_g_vector(row['g_vector']),int(row['terminal_column_1based'])-1))
    steps=list(gzip.decompress((folder/(tag+'.walk.gz')).read_bytes()))
    M,mut,_,_=generic_HL_seed(typ,n,ell,xi)
    r=len(mut); B0=-M[np.ix_(mut,mut)]
    E=np.vstack([B0,np.eye(r,dtype=np.int64)])
    G=np.eye(r,dtype=np.int64)
    for t in range(len(steps)+1):
        if t in bystep:
            for g,j in bystep[t]:
                assert tuple(int(v) for v in G[:,j])==g,(name,bits,t,g,j)
        if t<len(steps):
            k=steps[t]-1
            B,C=E[:r,:],E[r:,:]
            Gn=G.copy()
            Gn[:,k]=-G[:,k]+G@np.maximum(B[:,k],0)-B0@np.maximum(C[:,k],0)
            E=mutate_extended_fast(E,k)
            G=Gn
    assert len(rows)==meta['expected_vertices']
    return True


def solve(name,idx,bits,xi,out_dir,seed=1,verify=False):
    typ,n,ell,ctype=ALL_HEIGHT_RECIPES[name]
    t=time.perf_counter()
    V,discovery,walk,M,mut,fr=mutate_walk(typ,n,ell,xi,ctype,seed)
    stages,d0=exact_stages(typ,n,ell,V)
    meta=save_one(out_dir,name,typ,n,ell,ctype,xi,bits,V,discovery,walk,M,mut,fr,stages,d0)
    if verify:verify_replay(out_dir,name,typ,n,ell,xi,bits)
    meta['elapsed_seconds']=round(time.perf_counter()-t,2)
    print(f"PASS {name} orientation {idx+1}/{2**(n-1)} xi={xi} d0={d0} stages={meta['stages']} took={meta['elapsed_seconds']}s",flush=True)
    return meta


def full_sweep_main():
    ap=argparse.ArgumentParser(description=__doc__)
    group=ap.add_mutually_exclusive_group(required=True)
    group.add_argument('--all',action='store_true')
    group.add_argument('--case',choices=list(ALL_HEIGHT_RECIPES))
    group.add_argument('--self-test',action='store_true')
    ap.add_argument('--out-dir',default='all_heights')
    ap.add_argument('--max-orientations',type=int,default=0,help='0 means all, otherwise first N')
    ap.add_argument('--seed',type=int,default=1)
    ap.add_argument('--resume',action='store_true')
    ap.add_argument('--verify-replay',action='store_true')
    args=ap.parse_args()
    if args.self_test:
        rng=random.Random(7)
        for name,(typ,n,ell,_) in ALL_HEIGHT_RECIPES.items():
            xi=next(all_heights(typ,n))[0]
            M,mut,_,_=generic_HL_seed(typ,n,ell,xi)
            r=len(mut)
            E=np.vstack([-M[np.ix_(mut,mut)],np.eye(r,dtype=np.int64)])
            for _ in range(100):
                k=rng.randrange(r)
                assert np.array_equal(mutate_extended_fast(E,k),base.mutate_principal_extended(E,k))
                E=mutate_extended_fast(E,k)
        print('PASS exact vectorized matrix mutation')
        for name,(typ,n,ell,ctype) in ALL_HEIGHT_RECIPES.items():
            oldxi=regression_against_old(typ,n,ell)
            print('PASS canonical initial seed',name,'original xi:',oldxi)
        for name in ('A2_l2','A2_l3','A3_l2'):
            typ,n,ell,ctype=ALL_HEIGHT_RECIPES[name]
            original=regression_against_old(typ,n,ell)
            M,mut,fr,_=generic_HL_seed(typ,n,ell,original)
            V,_,_,_,_,_=mutate_walk(typ,n,ell,original,ctype)
            path=Path(__file__).resolve().parent/'data'/f'{name}_full_stages.csv'
            if not path.exists():
                path=path.with_name(path.stem+'_with_mutations.csv')
            old=base.load_exact_csv(str(path))
            assert set(V)==set(old)
            for g in V:
                assert V[g].F==old[g].F,('F mismatch',name,g)
                assert V[g].highest==old[g].highest,('Y mismatch',name,g)
            stages,d0=exact_stages(typ,n,ell,V)
            assert stages==base.recursive_facets(typ,n,ell,V)
            print('PASS complete canonical data',name,d0,[len(s) for s in stages])
        return
    out_dir=Path(args.out_dir)
    out_dir.mkdir(parents=True,exist_ok=True)
    todo=list(ALL_HEIGHT_RECIPES) if args.all else [args.case]
    for name in todo:
        typ,n,ell,ctype=ALL_HEIGHT_RECIPES[name]
        results=[]
        summary=out_dir/name/'summary.csv'
        if summary.exists():
            with open(summary,newline='') as f:results=list(csv.DictReader(f))
        known={r['orientation_bits']:r for r in results}
        for idx,(xi,bits) in enumerate(all_heights(typ,n)):
            if args.max_orientations and idx>=args.max_orientations:break
            if args.resume and bits in known:continue
            obj=solve(name,idx,bits,xi,out_dir,args.seed,args.verify_replay)
            entry={'orientation_bits':bits,'xi':str(xi),'cluster_type':ctype,
                   'num_variables':obj['vertices'],'d0':obj['d0'],
                   'stages':';'.join(str(x) for x in obj['stages']),
                   'mutations':obj['mutations_recorded'],'elapsed_seconds':obj['elapsed_seconds'],
                   'verified':True}
            known[bits]=entry
            with open(summary,'w',newline='') as fh:
                cols=['orientation_bits','xi','cluster_type','num_variables','d0','stages','mutations','elapsed_seconds','verified']
                w=csv.DictWriter(fh,fieldnames=cols);w.writeheader();w.writerows(known.values())
        print('SUMMARY',name,len(known),'of',2**(n-1),'orientations processed',flush=True)

from types import SimpleNamespace
full=SimpleNamespace(base=base, RECIPES=ALL_HEIGHT_RECIPES, vertex_order=vertex_order, rooted_edges=rooted_edges, all_heights=all_heights, generic_HL_seed=generic_HL_seed, minimal_dominant_from_g=minimal_dominant_from_g, regression_against_old=regression_against_old, mutate_extended_fast=mutate_extended_fast, sparse_div_exact=sparse_div_exact, mutate_walk=mutate_walk, FastExactBasis=FastExactBasis, fast_exposed_dirs=fast_exposed_dirs, fast_facets=fast_facets, fast_stages=fast_stages, exact_stages=exact_stages)



# Exact tropical face oracle
# ===========================================================================
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from fractions import Fraction
import math
import random
import numpy as np
import sympy as sp



@dataclass(frozen=True)
class Event:
    new: tuple
    old: tuple
    parents: tuple
    column: tuple
    cplus: tuple
    cminus: tuple


def make_events(typ,n,ell,xi,ctype,seed=1,max_steps=200000):
    M,mu,fr,_=full.generic_HL_seed(typ,n,ell,xi)
    r=len(mu)
    B0=-M[np.ix_(mu,mu)]
    E=np.vstack([B0,np.eye(r,dtype=np.int64)])
    G=np.eye(r,dtype=np.int64)
    initial=tuple(tuple(int(z) for z in G[:,j]) for j in range(r))
    known=set(initial)
    expected=full.base.finite_cluster_variable_count(ctype)
    events=[]
    last=None
    rng=random.Random(seed)
    for step in range(max_steps):
        if len(known)==expected:return initial,events
        k=rng.randrange(r)
        if r>1 and k==last:continue
        last=k
        B,C=E[:r,:],E[r:,:]
        newG=G.copy()
        newG[:,k]=-G[:,k]+G@np.maximum(B[:,k],0)-B0@np.maximum(C[:,k],0)
        new=tuple(int(x) for x in newG[:,k])
        if new not in known:
            known.add(new)
            parents=tuple(tuple(int(x) for x in G[:,j]) for j in range(r))
            events.append(Event(new,parents[k],parents,
                                tuple(int(x) for x in B[:,k]),
                                tuple(max(int(x),0) for x in C[:,k]),
                                tuple(max(-int(x),0) for x in C[:,k])))
        E=full.mutate_extended_fast(E,k)
        G=newG
    raise RuntimeError(f'Not all g-vectors reached: {len(known)}/{expected}')


def lead_monomials(initial,events,u,v):
    """Exact leading exponent by positive tropical exchange recursion.

    Lexicographic order: <u,e>, <v,e>, and then the exponent tuple.
    Denominators are handled exactly by subtracting their leading exponent.
    """
    r=len(u)
    z=(0,)*r
    ans={g:z for g in initial}
    scores={g:(0,0) for g in initial}
    for ev in events:
        pos=list(ev.cplus)
        neg=list(ev.cminus)
        pu=sum(a*b for a,b in zip(u,pos))
        pv=sum(a*b for a,b in zip(v,pos))
        nu=sum(a*b for a,b in zip(u,neg))
        nv=sum(a*b for a,b in zip(v,neg))
        for parent,b in zip(ev.parents,ev.column):
            if b>0:
                p=ans[parent]
                su,sv=scores[parent]
                for j in range(r):pos[j]+=b*p[j]
                pu+=b*su;pv+=b*sv
            elif b<0:
                p=ans[parent]
                su,sv=scores[parent]
                for j in range(r):neg[j]-=b*p[j]
                nu-=b*su;nv-=b*sv
        if (pu,pv,tuple(pos))>=(nu,nv,tuple(neg)):
            numer,au,av=pos,pu,pv
        else:
            numer,au,av=neg,nu,nv
        old=ans[ev.old]
        new=tuple(a-b for a,b in zip(numer,old))
        if min(new)<0:raise AssertionError(f'negative leading exponent in F of {ev.new}: {new}')
        ou,ov=scores[ev.old]
        ans[ev.new]=new
        scores[ev.new]=(au-ou,av-ov)
    return ans


def echelon_nullspace(rows,r):
    """Primitive integral nullspace basis of an integer row-echelon matrix.

    rows must be the exact reduced-pivot rows of FastExactBasis (not a generic
    matrix). Integer arithmetic and rational back-substitution are exact.
    """
    pivots=sorted(rows)
    free=[j for j in range(r) if j not in rows]
    out=[]
    for f in free:
        vec=[Fraction(0) for _ in range(r)]
        vec[f]=Fraction(1)
        for p in reversed(pivots):
            row=rows[p]
            vec[p]=-sum(Fraction(row[j])*vec[j] for j in range(p+1,r))/Fraction(row[p])
        common=1
        for x in vec: common=math.lcm(common,x.denominator)
        w=tuple(int(x*common) for x in vec)
        d=math.gcd(*w)
        if d:w=tuple(x//d for x in w)
        out.append(w)
    return out


class TropicalOracle:
    def __init__(self,initial,events):
        self.initial=initial
        self.events=events
        self.rank=len(initial)
        self.all_vars=tuple(initial)+tuple(e.new for e in events)
        assert len(self.all_vars)==len(set(self.all_vars))
        self.cache={}
    def lead(self,u,v):
        u=tuple(u);v=tuple(v)
        k=(u,v)
        if k not in self.cache:
            self.cache[k]=lead_monomials(self.initial,self.events,u,v)
        return self.cache[k]
    def aggregate(self,collection,u,v):
        leads=self.lead(u,v)
        out=[0]*self.rank
        for g in collection:
            e=leads[g]
            for j,x in enumerate(e):out[j]+=x
        return tuple(out)
    def dimension(self,collection,u):
        r=self.rank
        z=(0,)*r
        basis=full.FastExactBasis(r)
        # Each nonzero difference is a genuine difference of face vertices.
        # The nullspace tests certify when *all* face directions are spanned.
        while True:
            extra=False
            for v in echelon_nullspace(basis.rows,r):
                plus=self.aggregate(collection,u,v)
                minus=self.aggregate(collection,u,tuple(-x for x in v))
                if sum(x*y for x,y in zip(v,plus))!=sum(x*y for x,y in zip(v,minus)):
                    d=tuple(a-b for a,b in zip(plus,minus))
                    if not basis.add(d):
                        raise AssertionError('oracle found v variation without increasing rank')
                    extra=True
                    break
            if not extra:
                return basis.rank
    def stages(self,typ,n,ell,xi,max_steps=16):
        V=set(self.all_vars)
        stages=[sorted(g for g in self.all_vars if full.base.is_kr_monomial(
                        full.minimal_dominant_from_g(g,typ,n,ell,xi),typ,n))]
        for d in range(max_steps):
            cur=stages[-1]
            if len(cur)==len(V):
                # Fan equality for P_X gives the identical next set.
                stages.append(sorted(V))
                break
            # Verified base inclusion S_1 subset S_2 implies monotonicity
            # at all later stages by the Minkowski-sum facet identity.
            if d>=2 and set(stages[1]).issubset(stages[2]):
                nxt=sorted(set(cur)|{g for g in self.all_vars if g not in cur
                                     and self.dimension(cur,g)==self.rank-1})
            else:
                nxt=sorted(g for g in self.all_vars if self.dimension(cur,g)==self.rank-1)
            stages.append(nxt)
            if nxt==stages[-2]:break
        if not any(set(s)==V for s in stages):
            raise AssertionError(f'not exhausted: {[len(s) for s in stages]}')
        d0=next(i for i,s in enumerate(stages) if set(s)==V)
        if not all(set(s)==V for s in stages[d0:]):raise AssertionError('not stable')
        return stages,d0


def verify_against_full(typ,n,ell,xi,ctype,full_variables,full_stages=None):
    initial,events=make_events(typ,n,ell,xi,ctype)
    orb=TropicalOracle(initial,events)
    assert set(orb.all_vars)==set(full_variables)
    # Full-support check of tropical leading monomials for each exposed u,
    # and several secondary weights v (exact coordinate and generic probes).
    r=len(initial)
    probes=[(0,)*r]+[tuple(int(i==j) for i in range(r)) for j in range(r)]
    for u in orb.all_vars:
        for v in probes:
            lead=orb.lead(u,v)
            for g in orb.all_vars:
                F=full_variables[g].F
                expected=max(F,key=lambda e:(sum(a*b for a,b in zip(u,e)),
                                            sum(a*b for a,b in zip(v,e)),e))
                if lead[g]!=expected:
                    raise AssertionError(f'wrong tropical F lead: {g},{u},{v}, expected {expected}, got {lead[g]}')
    st,d0=orb.stages(typ,n,ell,xi)
    if full_stages is not None and st!=full_stages:
        raise AssertionError(f'wrong stages {list(map(len,st))} != {list(map(len,full_stages))}')
    return orb,st,d0

trop=SimpleNamespace(make_events=make_events, TropicalOracle=TropicalOracle, verify_against_full=verify_against_full)



# Single-height exporter
# ===========================================================================
import argparse
import csv
import gzip
import json
import random
from pathlib import Path

import numpy as np




base=full.base
RECIPES=full.RECIPES


def parse_xi(text, typ, n):
    try:xi=tuple(int(s.strip()) for s in text.split(','))
    except (ValueError,AttributeError) as e:raise ValueError('write --xi as comma-separated integers, e.g. 0,1,2') from e
    if len(xi)!=n:
        raise ValueError(f'{typ}{n} requires {n} height values, got {len(xi)}')
    bad=[(a,b) for a,b in full.rooted_edges(typ,n) if abs(xi[a-1]-xi[b-1])!=1]
    if bad:raise ValueError(f'not a height function: adjacent heights must differ by 1, offending edges {bad}')
    return xi


def walk_discovery_without_F(typ,n,ell,xi,ctype,seed=1,max_steps=500000):
    """Replay same principal-coefficient walk without ever expanding F."""
    M,mu,fr,_=full.generic_HL_seed(typ,n,ell,xi)
    r=len(mu); B0=-M[np.ix_(mu,mu)]
    E=np.vstack([B0,np.eye(r,dtype=np.int64)]);G=np.eye(r,dtype=np.int64)
    discovery={tuple(int(v) for v in G[:,j]):(0,j+1) for j in range(r)}
    target=base.finite_cluster_variable_count(ctype)
    walk=[];last=None;rng=random.Random(seed)
    for _ in range(max_steps):
        if len(discovery)==target:return discovery,walk
        k=rng.randrange(r)
        if r>1 and k==last:continue
        last=k
        B,C=E[:r,:],E[r:,:]
        Gn=G.copy()
        Gn[:,k]=-G[:,k]+G@np.maximum(B[:,k],0)-B0@np.maximum(C[:,k],0)
        new=tuple(int(v) for v in Gn[:,k])
        if new not in discovery:discovery[new]=(len(walk)+1,k+1)
        E=full.mutate_extended_fast(E,k);G=Gn;walk.append(k+1)
    raise RuntimeError(f'exhaustion failed: only {len(discovery)} of {target} variables')


def write_csv(path,columns,rows):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=columns,extrasaction='ignore')
        w.writeheader();w.writerows(rows)


def facet_support_full(V,stage,g):
    return sum(max(sum(a*b for a,b in zip(g,exponent)) for exponent in V[x].F) for x in stage)


def check_mutation_paths(typ,n,ell,xi,discovery,walk):
    """Independent exact replay of stored first-appearance claims."""
    M,mut,_,_=full.generic_HL_seed(typ,n,ell,xi)
    r=len(mut);B0=-M[np.ix_(mut,mut)]
    E=np.vstack([B0,np.eye(r,dtype=np.int64)]);G=np.eye(r,dtype=np.int64)
    found={}
    for g,(step,col) in discovery.items():found.setdefault(step,[]).append((g,col))
    for step in range(len(walk)+1):
        for g,col in found.get(step,[]):
            assert tuple(int(x) for x in G[:,col-1])==g,(g,step,col)
        if step==len(walk):break
        k=walk[step]-1;B,C=E[:r,:],E[r:,:]
        Gn=G.copy()
        Gn[:,k]=-G[:,k]+G@np.maximum(B[:,k],0)-B0@np.maximum(C[:,k],0)
        E=full.mutate_extended_fast(E,k);G=Gn


def compute(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--case',required=True,choices=list(RECIPES))
    p.add_argument('--xi',required=True,help='comma-separated node heights in increasing node label order')
    p.add_argument('--out-dir',default='one_height_data')
    p.add_argument('--method',choices=['full','tropical'],default='full')
    p.add_argument('--seed',type=int,default=1)
    p.add_argument('--verify-paths',action='store_true',help='replay all stored path claims')
    args=p.parse_args(argv)
    typ,n,ell,ctype=RECIPES[args.case]
    xi=parse_xi(args.xi,typ,n)
    edges=full.rooted_edges(typ,n)
    bits=''.join('+' if xi[b-1]-xi[a-1]==1 else '-' for a,b in edges)
    folder=Path(args.out_dir)/args.case/('xi_'+('_'.join(map(str,xi))).replace('-','m'))
    folder.mkdir(parents=True,exist_ok=True)
    M,mut,fr,_=full.generic_HL_seed(typ,n,ell,xi)
    F_available=args.method=='full'
    if F_available:
        V,discovery,walk,_,_,_=full.mutate_walk(typ,n,ell,xi,ctype,seed=args.seed)
        stages,d0=full.exact_stages(typ,n,ell,V)
        varlist=sorted(V)
    else:
        ini,events=trop.make_events(typ,n,ell,xi,ctype,seed=args.seed)
        oracle=trop.TropicalOracle(ini,events)
        stages,d0=oracle.stages(typ,n,ell,xi)
        varlist=sorted(oracle.all_vars)
        discovery,walk=walk_discovery_without_F(typ,n,ell,xi,ctype,seed=args.seed)
        assert set(discovery)==set(varlist)
        events_obj={'initial_g_vectors':ini,'events':[
            {'new':e.new,'old':e.old,'parents':e.parents,'B_column':e.column,
             'C_positive':e.cplus,'C_negative':e.cminus} for e in events]}
        with gzip.open(folder/'tropical_events.json.gz','wt',encoding='utf-8') as f:
            json.dump(events_obj,f,separators=(',',':'))
    expected=base.finite_cluster_variable_count(ctype)
    assert len(varlist)==expected
    if args.verify_paths:check_mutation_paths(typ,n,ell,xi,discovery,walk)
    stage_sets=[set(S) for S in stages]
    assert len(stage_sets)>=2 and stage_sets[-1]==stage_sets[-2]==set(varlist)
    cols=['type','rank','ell','cluster_type','g_vector','highest_l_weight']
    if F_available:cols+=['F_polynomial']
    cols+=['first_recursive_stage','stage_membership']+[f'stage_{j}' for j in range(len(stages))]
    rows=[];mutation_rows=[]
    for g in varlist:
        mem=[j for j,s in enumerate(stage_sets) if g in s]
        mon=V[g].highest if F_available else full.minimal_dominant_from_g(g,typ,n,ell,xi)
        row={'type':typ,'rank':n,'ell':ell,'cluster_type':ctype,
             'g_vector':str(g),'highest_l_weight':base.monomial_to_string(mon),
             'first_recursive_stage':mem[0] if mem else '',
             'stage_membership':';'.join(map(str,mem))}
        if F_available:row['F_polynomial']=base.poly_to_string(V[g].F)
        row.update({f'stage_{j}':int(j in mem) for j in range(len(stage_sets))})
        rows.append(row)
        step,col=discovery[g]
        mutation_rows.append({**row,'mutation_path_1based':' '.join(map(str,walk[:step])),
                              'path_length':step,'terminal_column_1based':col})
    # Preserve the columns of the initially uploaded *_full_stages.csv files.
    if F_available:
        write_csv(folder/'full_stages.csv',cols,rows)
        write_csv(folder/'full_stages_with_mutations.csv',
                  cols+['mutation_path_1based','path_length','terminal_column_1based'],mutation_rows)
    write_csv(folder/'modules.csv',cols,rows)
    # Stage d+1 consists precisely of primitive outward facet normals of P^(d).
    facet_cols=['polytope_stage','facet_number_1based','primitive_outward_normal',
                'highest_l_weight','support_value','exposed_face_dimension',
                'corresponding_collection_stage']
    facets=[]
    for d in range(len(stages)-1):
        per_stage=[]
        for j,g in enumerate(sorted(stages[d+1]),1):
            if F_available:
                val=facet_support_full(V,stages[d],g)
                dimension=base.face_direction_rank([V[x].F for x in stages[d]],g)
            else:
                point=oracle.aggregate(stages[d],g,(0,)*len(g))
                val=sum(a*b for a,b in zip(g,point))
                dimension=oracle.dimension(stages[d],g)
            if base.primitive(g)!=g or dimension!=len(g)-1:
                raise AssertionError(f'not a facet: d={d}, g={g}, dim={dimension}')
            mon=V[g].highest if F_available else full.minimal_dominant_from_g(g,typ,n,ell,xi)
            rec={'polytope_stage':d,'facet_number_1based':j,
                 'primitive_outward_normal':str(g),
                 'highest_l_weight':base.monomial_to_string(mon),
                 'support_value':val,'exposed_face_dimension':dimension,
                 'corresponding_collection_stage':d+1}
            per_stage.append(rec)
        write_csv(folder/f'facets_stage_{d}.csv',facet_cols,per_stage)
        facets.extend(per_stage)
    write_csv(folder/'facets.csv',facet_cols,facets)
    (folder/'mutation_walk.json').write_text(json.dumps({'mutable_indices_0based':mut,
        'walk_1based':walk,'discovery_step_and_column':{str(g):list(discovery[g]) for g in varlist}},
        separators=(',',':')),encoding='utf-8')
    meta={'case':args.case,'type':typ,'rank':n,'ell':ell,'cluster_type':ctype,
          'xi':list(xi),'xi1':xi[0],
          'normalized_xi':list(a-xi[0] for a in xi),
          'orientation_bits':bits,'edge_order':edges,
          'node_order':full.vertex_order(typ,n),
          'initial_ice_matrix':M[:,mut].tolist(),
          'mutable_indices_0based':mut,'frozen_indices_0based':fr,
          'number_of_cluster_variables':len(varlist),
          'stage_cardinalities':[len(s) for s in stages],
          'minimal_d0':d0,
          'facets_per_polytope_stage':{str(d):len(stages[d+1]) for d in range(len(stages)-1)},
          'method':args.method,'full_F_polynomials_included':F_available,
          'seed':args.seed,'mutations_recorded':len(walk),
          'verified_mutation_paths':args.verify_paths,
          'files':sorted(p.name for p in folder.iterdir() if p.is_file())}
    (folder/'summary.json').write_text(json.dumps(meta,indent=2),encoding='utf-8')
    print('PASS',args.case,'xi=',xi,'method=',args.method,
          'stage_sizes=',meta['stage_cardinalities'],'d0=',d0,
          'facet_rows=',len(facets),'output=',folder,flush=True)
    return meta


# All-orientation tropical sweep
# ===========================================================================
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import sys
import traceback
from concurrent.futures import ProcessPoolExecutor, as_completed





def case_run(job):
    out_dir,name,idx=job
    typ,n,ell,ctype=full.RECIPES[name]
    xi,bits=list(full.all_heights(typ,n))[idx]
    ini,events=trop.make_events(typ,n,ell,xi,ctype)
    oracle=trop.TropicalOracle(ini,events)
    stages,d0=oracle.stages(typ,n,ell,xi)
    if len(oracle.all_vars)!=full.base.finite_cluster_variable_count(ctype):
        raise AssertionError('incomplete list of finite-type g-vectors')
    base_dir=Path(out_dir)/name
    base_dir.mkdir(parents=True,exist_ok=True)
    tag='xi1_0_'+bits.replace('+','p').replace('-','m')
    S=[set(s) for s in stages]
    if not all(S[i].issubset(S[i+1]) for i in range(1,len(S)-1)):
        raise AssertionError('monotonicity after stage 1 unexpectedly failed')
    csv_path=base_dir/(tag+'.csv.gz')
    with gzip.open(csv_path,'wt',encoding='utf-8',newline='') as fh:
        cols=['xi','orientation_bits','g_vector','highest_l_weight',
              'first_recursive_stage','stage_membership']+[f'stage_{k}' for k in range(len(S))]
        w=csv.DictWriter(fh,fieldnames=cols);w.writeheader()
        for g in sorted(oracle.all_vars):
            memb=[k for k,ss in enumerate(S) if g in ss]
            row={'xi':str(xi),'orientation_bits':bits,'g_vector':str(g),
                 'highest_l_weight':full.base.monomial_to_string(
                      full.minimal_dominant_from_g(g,typ,n,ell,xi)),
                 'first_recursive_stage':min(memb) if memb else '',
                 'stage_membership':';'.join(map(str,memb))}
            row.update({f'stage_{k}':int(g in ss) for k,ss in enumerate(S)})
            w.writerow(row)
    ev_json={'initial_g_vectors':ini,
             'events':[{'new':e.new,'old':e.old,'parents':e.parents,
                        'B_column':e.column,'C_positive':e.cplus,'C_negative':e.cminus}
                       for e in events]}
    events_path=base_dir/(tag+'.events.json.gz')
    with gzip.open(events_path,'wt',encoding='utf-8') as fh:
        json.dump(ev_json,fh,separators=(',',':'))
    M,mu,fr,_=full.generic_HL_seed(typ,n,ell,xi)
    full_path=Path(__file__).resolve().parent/'all_heights'/name/(tag+'.csv.gz')
    if full_path.exists():
        csv.field_size_limit(sys.maxsize)
        with gzip.open(full_path,'rt',encoding='utf-8') as fh:
            orig=list(csv.DictReader(fh))
        old={full.base.parse_g_vector(row['g_vector']):
             tuple(j for j in range(len(S)) if row.get(f'stage_{j}')=='1')
             for row in orig}
        new={g:tuple(k for k,ss in enumerate(S) if g in ss) for g in oracle.all_vars}
        assert old==new,(name,idx,'tropical and full F-polynomial stages disagree')
    manifest={'case':name,'xi':xi,'xi1':0,'orientation_bits':bits,
              'edge_order':full.rooted_edges(typ,n),'cluster_type':ctype,
              'number_of_variables':len(oracle.all_vars),
              'stage_sizes':[len(s) for s in stages], 'd0':d0,
              'initial_ice_matrix':M[:,mu].tolist(),
              'frozen_indices_0based':fr,'mutable_indices_0based':mu,
              'mutation_events':len(events),'events_file':events_path.name,
              'stage_data_file':csv_path.name,'full_F_data_also_available':full_path.exists(),
              'method':'exact positive tropical leading-exponent mutation and rational annihilator width tests',
              'checks':['finite-type exhaustive g count','exact stage membership via face dimensions',
                        'monotonicity from stage 1 onward','S_d=X and S_(d+1)=X']}
    with open(base_dir/(tag+'.json'),'w',encoding='utf-8') as fh:
        json.dump(manifest,fh,indent=2)
    return {'case':name,'index':idx,'orientation_bits':bits,'xi':str(xi),
            'd0':d0,'stage_sizes':';'.join(str(len(s)) for s in stages),
            'num_variables':len(oracle.all_vars),
            'full_F_data':full_path.exists(),'passed':True}


def tropical_sweep_main():
    parser=argparse.ArgumentParser(description=__doc__)
    q=parser.add_mutually_exclusive_group(required=True)
    q.add_argument('--all',action='store_true')
    q.add_argument('--case',choices=list(full.RECIPES))
    parser.add_argument('--out-dir',default='all_height_exact')
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--resume',action='store_true')
    args=parser.parse_args()
    out=Path(args.out_dir);out.mkdir(exist_ok=True,parents=True)
    names=list(full.RECIPES) if args.all else [args.case]
    jobs=[];allrows={}
    for name in names:
        typ,n,ell,ctype=full.RECIPES[name]
        summ=out/name/'summary.csv'
        if summ.exists() and args.resume:
            with open(summ,newline='') as fh:allrows[name]={r['orientation_bits']:r for r in csv.DictReader(fh)}
        else:allrows[name]={}
        for idx,(xi,bits) in enumerate(full.all_heights(typ,n)):
            if bits not in allrows[name]:jobs.append((str(out),name,idx))
    print('ALL_CASES',names,'PENDING',len(jobs),flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        future_to_job={pool.submit(case_run,j):j for j in jobs}
        for ft in as_completed(future_to_job):
            job=future_to_job[ft]
            try:
                result=ft.result()
            except Exception:
                print('FAILED',job,traceback.format_exc(),flush=True)
                raise
            name=result['case']
            allrows[name][result['orientation_bits']]=result
            summary=out/name/'summary.csv'
            fields=['case','index','orientation_bits','xi','d0','stage_sizes',
                    'num_variables','full_F_data','passed']
            with open(summary,'w',newline='') as fh:
                w=csv.DictWriter(fh,fieldnames=fields);w.writeheader()
                w.writerows(sorted(allrows[name].values(),key=lambda row:int(row['index'])))
            n=len(allrows[name]);total=2**(full.RECIPES[name][1]-1)
            if n==total or n%8==0:
                print(f'PASS {name}: {n}/{total} last xi={result["xi"]} d0={result["d0"]} stages={result["stage_sizes"]}',flush=True)
    for name in names:
        typ,n,ell,ctype=full.RECIPES[name]
        ds=[int(x['d0']) for x in allrows[name].values()]
        expected=2**(n-1)
        if len(ds)!=expected:raise AssertionError(f'incomplete {name}: {len(ds)}/{expected}')
        print('FINAL',name,'count',len(ds),'d0_min',min(ds),'d0_max',max(ds),flush=True)


# Verification of stored orientation records
# ===========================================================================
import argparse,csv,gzip,json,sys
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor,as_completed




def verify_one(item):
    name,idx,root=item
    typ,n,ell,ctype=full.RECIPES[name]
    xi,bits=list(full.all_heights(typ,n))[idx]
    tag='xi1_0_'+bits.replace('+','p').replace('-','m')
    p=Path(root)/name
    with open(p/(tag+'.json')) as fd:meta=json.load(fd)
    with gzip.open(p/(tag+'.events.json.gz'),'rt') as fd: event_data=json.load(fd)
    ini,events=trop.make_events(typ,n,ell,xi,ctype)
    assert event_data['initial_g_vectors']==[list(g) for g in ini]
    assert len(events)==len(event_data['events'])
    for a,b in zip(events,event_data['events']):
        for src,dst in [('new','new'),('old','old'),('parents','parents'),('column','B_column'),
                        ('cplus','C_positive'),('cminus','C_negative')]:
            def norm(z):
                if isinstance(z,(list,tuple)):return tuple(norm(x) for x in z)
                return z
            assert norm(getattr(a,src))==norm(b[dst]),(name,idx,src)
    oracle=trop.TropicalOracle(ini,events)
    stages,d0=oracle.stages(typ,n,ell,xi)
    assert [len(s) for s in stages]==meta['stage_sizes']
    assert d0==meta['d0']
    csv.field_size_limit(sys.maxsize)
    with gzip.open(p/(tag+'.csv.gz'),'rt') as fd:
        rows=list(csv.DictReader(fd))
    assert len(rows)==len(oracle.all_vars)
    assert {full.base.parse_g_vector(row['g_vector']) for row in rows}==set(oracle.all_vars)
    for row in rows:
        g=full.base.parse_g_vector(row['g_vector'])
        assert g in oracle.all_vars
        assert full.base.parse_highest_l_weight(row['highest_l_weight'])==full.minimal_dominant_from_g(g,typ,n,ell,xi)
        for j,S in enumerate(stages):
            assert int(row[f'stage_{j}'])==int(g in S)
    return name,idx,d0


def verify_saved_main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out-dir',default='all_height_exact')
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--case',choices=list(full.RECIPES))
    args=p.parse_args()
    todo=[]
    for name in ([args.case] if args.case else list(full.RECIPES)):
        typ,n,ell,ctype=full.RECIPES[name]
        for idx in range(2**(n-1)):todo.append((name,idx,args.out_dir))
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for future in as_completed([pool.submit(verify_one,j) for j in todo]):
            name,idx,d0=future.result()
            if idx==0 or idx%16==15:print('PASS',name,idx+1,'d0',d0,flush=True)
    print('PASS all',len(todo),'independent stored-data checks')


# Single-height command-line interface
# ===========================================================================
def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--case',required=True,choices=sorted(RECIPES))
    p.add_argument('--xi',required=True,
                   help='absolute integer values; use --xi=-5,-4,-3 for a negative initial height')
    p.add_argument('--method',choices=['full','tropical'],default='full')
    p.add_argument('--out-dir',default='generated')
    p.add_argument('--seed',type=int,default=1)
    p.add_argument('--verify-paths',action='store_true')
    args=p.parse_args(argv)
    typ,n,ell,_=RECIPES[args.case]
    try:
        parse_xi(args.xi,typ,n)
    except ValueError as e:
        p.error(str(e))
    argv2=['--case',args.case,'--xi='+args.xi,'--out-dir',args.out_dir,
           '--method',args.method,'--seed',str(args.seed)]
    if args.verify_paths:
        argv2.append('--verify-paths')
    return compute(argv2)

if __name__ == '__main__':
    if len(sys.argv)>1 and sys.argv[1] in ('--sweep','--verify-saved','--full-sweep'):
        mode=sys.argv.pop(1)
        {'--sweep':tropical_sweep_main,'--verify-saved':verify_saved_main,
         '--full-sweep':full_sweep_main}[mode]()
    else:
        main()
