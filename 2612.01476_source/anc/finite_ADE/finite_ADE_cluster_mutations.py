#!/usr/bin/env python3
"""Exact cluster-mutation certificates for the finite ADE data tables.

Regenerates complete finite-type tables when requested, using the shared
exact generator in finite_ADE_newton_data.py. Verification reads the stored
g-vectors and replays every mutation certificate from the original
Hernandez--Leclerc seed. Common path prefixes are replayed only once.

The resulting CSV includes three mutation-certificate columns:
  mutation_path_1based, path_length, terminal_column_1based.
All mutations use exact integers. 
"""
from __future__ import annotations
import argparse, ast, csv, random, tempfile
from collections import deque
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
DATA=HERE/'data'

def load_newton_module():
    import finite_ADE_newton_data as mod
    return mod

NEWTON=load_newton_module()
RECIPES=[
 ('A',2,2,'A2_l2_full_stages.csv'),('A',2,3,'A2_l3_full_stages.csv'),
 ('A',2,4,'A2_l4_full_stages.csv'),('A',3,2,'A3_l2_full_stages.csv'),
 ('A',4,2,'A4_l2_full_stages.csv'),('D',4,1,'D4_l1_full_stages.csv'),
 ('D',5,1,'D5_l1_full_stages.csv'),('D',6,1,'D6_l1_full_stages.csv'),
 ('D',7,1,'D7_l1_full_stages.csv'),('D',8,1,'D8_l1_full_stages.csv'),
 ('E',6,1,'E6_l1_full_stages.csv'),('E',7,1,'E7_l1_full_stages.csv'),
 ('E',8,1,'E8_l1_full_stages.csv')]

def parse_g(x): return tuple(map(int,ast.literal_eval(x)))

def init_seed(typ,rank,ell):
    M,mutable,_=NEWTON.initial_exchange_matrix(typ,rank,ell)
    B=(-M[np.ix_(mutable,mutable)]).astype(np.int64)
    r=len(mutable)
    return B,np.eye(r,dtype=np.int64),np.eye(r,dtype=np.int64)

def mutate(B,C,G,k):
    r=B.shape[0]
    eps=next((1 if C[i,k]>0 else -1 for i in range(r) if C[i,k]!=0),None)
    if eps is None: raise AssertionError('zero C-column')
    if any(eps*int(x)<0 for x in C[:,k]): raise AssertionError('C-column not sign coherent')
    B2=np.empty_like(B)
    for i in range(r):
        for j in range(r):
            if i==k or j==k: B2[i,j]=-B[i,j]
            else:
                B2[i,j]=B[i,j]+max(0,int(B[i,k]))*max(0,int(B[k,j]))-max(0,-int(B[i,k]))*max(0,-int(B[k,j]))
    C2=C.copy(); C2[:,k]=-C[:,k]
    for j in range(r):
        if j!=k: C2[:,j]=C[:,j]+max(0,eps*int(B[k,j]))*C[:,k]
    G2=G.copy(); G2[:,k]=-G[:,k]
    for j in range(r):
        if j!=k: G2[:,k]+=max(0,eps*int(B[k,j]))*G[:,j]
    return B2,C2,G2

def find_paths(typ,rank,ell,targets):
    targets=set(targets); B,C,G=init_seed(typ,rank,ell); r=B.shape[0]; found={}
    def scan(G,path):
        for j in range(r):
            g=tuple(map(int,G[:,j]))
            if g in targets and g not in found: found[g]=(path,j)
    scan(G,())
    q=deque([(B,C,G,())]); seen={(B.tobytes(),C.tobytes())}
    while q and len(found)<len(targets):
        B,C,G,path=q.popleft()
        for k in range(r):
            B2,C2,G2=mutate(B,C,G,k); key=(B2.tobytes(),C2.tobytes())
            if key in seen: continue
            seen.add(key); p=path+(k,); scan(G2,p); q.append((B2,C2,G2,p))
    missing=targets-set(found)
    if missing: raise RuntimeError(f'{typ}{rank}, ell={ell}: {len(missing)} target g-vectors not found')
    return found,len(seen)


def find_paths_random(typ,rank,ell,targets,seed=1,max_steps=500000):
    targets=set(targets); B,C,G=init_seed(typ,rank,ell); r=B.shape[0]; found={}; path=[]; last=None
    def scan():
        for j in range(r):
            g=tuple(map(int,G[:,j]))
            if g in targets and g not in found: found[g]=(tuple(path),j)
    scan(); random.seed(int(seed))
    for _ in range(max_steps):
        if len(found)==len(targets): break
        k=random.randrange(r)
        if r>1 and k==last: continue
        last=k; B,C,G=mutate(B,C,G,k); path.append(k); scan()
    missing=targets-set(found)
    if missing: raise RuntimeError(f'{typ}{rank}, ell={ell}: random walk missed {len(missing)} target g-vectors')
    return found,len(path)

def augment_one(typ,rank,ell,src,dst):
    rows=list(csv.DictReader(open(src,newline='')))
    targets=[parse_g(r['g_vector']) for r in rows]
    paths,nseeds=(find_paths_random(typ,rank,ell,targets) if rank>=7 else find_paths(typ,rank,ell,targets))
    fields=list(rows[0].keys())+['mutation_path_1based','path_length','terminal_column_1based']
    with open(dst,'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=fields); w.writeheader()
        for row in rows:
            g=parse_g(row['g_vector']); path,col=paths[g]
            row=dict(row); row['mutation_path_1based']=' '.join(str(k+1) for k in path)
            row['path_length']=str(len(path)); row['terminal_column_1based']=str(col+1); w.writerow(row)
    mx=max(len(paths[g][0]) for g in targets)
    print(f'PASS {Path(src).name}: targets={len(targets)} search_steps={nseeds} max_path={mx} -> {Path(dst).name}')

def replay_path(typ,rank,ell,path):
    B,C,G=init_seed(typ,rank,ell)
    for k in path: B,C,G=mutate(B,C,G,k)
    return G

def verify_one(typ,rank,ell,path):
    with open(path,newline='') as fh:
        rows=list(csv.DictReader(fh))
    recipe=next(r for r in NEWTON.PAPER_DATA_RECIPES if r[:3]==(typ,rank,ell))
    expected=NEWTON.finite_cluster_variable_count(recipe[3])
    if len(rows)!=expected or len({parse_g(row['g_vector']) for row in rows})!=expected:
        raise AssertionError(f'{path}: wrong number of distinct cluster g-vectors')
    tree={}; claims={}; mx=0
    for row in rows:
        p=tuple(int(x)-1 for x in row['mutation_path_1based'].split())
        if int(row['path_length'])!=len(p):
            raise AssertionError('incorrect recorded path length')
        col=int(row['terminal_column_1based'])-1; g=parse_g(row['g_vector'])
        claims.setdefault(p,[]).append((col,g)); mx=max(mx,len(p))
        node=tree
        for k in p: node=node.setdefault(k,{})
    B,C,G=init_seed(typ,rank,ell)
    stack=[(tree,(),B,C,G)]
    checked=0
    while stack:
        node,p,B,C,G=stack.pop()
        for col,g in claims.get(p,[]):
            if not 0<=col<G.shape[1] or tuple(map(int,G[:,col]))!=g:
                raise AssertionError(f'{path}: bad mutation certificate {g}')
            checked+=1
        for k,child in node.items():
            if not 0<=k<G.shape[1]: raise AssertionError('invalid mutation index')
            stack.append((child,p+(k,),*mutate(B,C,G,k)))
    if checked!=len(rows): raise AssertionError('incomplete replay')
    print(f'PASS replay {Path(path).name}: rows={len(rows)} bad=0 max_path={mx}',flush=True)


def regenerate_one(typ,rank,ell,name):
    """Recompute the exact table and mutation paths without retaining an intermediate CSV."""
    recipe=next((r for r in NEWTON.PAPER_DATA_RECIPES if r[:3]==(typ,rank,ell)),None)
    if recipe is None: raise ValueError((typ,rank,ell))
    _,_,_,cluster_type,_,seed=recipe
    dst=DATA/name.replace('.csv','_with_mutations.csv')
    with tempfile.TemporaryDirectory(prefix='finite_ADE_') as folder:
        source=Path(folder)/name
        NEWTON.generate_one_csv(typ,rank,ell,cluster_type,str(source),random_seed=seed)
        augment_one(typ,rank,ell,source,dst)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--augment-all',action='store_true',help='regenerate the complete CSV tables and mutation certificates')
    ap.add_argument('--verify-all',action='store_true',help='replay every augmented certificate')
    args=ap.parse_args()
    if not (args.augment_all or args.verify_all): args.augment_all=args.verify_all=True
    if args.augment_all:
        NEWTON.generate_paper_csvs(DATA)
    if args.verify_all:
        for typ,rank,ell,name in RECIPES:
            verify_one(typ,rank,ell,DATA/name.replace('.csv','_with_mutations.csv'))
if __name__=='__main__': main()
