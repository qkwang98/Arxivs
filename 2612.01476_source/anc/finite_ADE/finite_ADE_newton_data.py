#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""Standalone exact Sage companion for the finite simply-laced ADE Newton-polytope paper.

The program computes exact cluster variables, F-polynomials, and recursive
Newton-polytope stages for the finite-type examples in the manuscript.

Run with Sage from a terminal, for example:

    python finite_ADE_newton_data.py A 2 2 --cluster-type D4 \
        --recursive --csv data/A2_l2_full_stages.csv

In a Sage/Jupyter notebook, load the file and call functions directly; Jupyter's
Jupyter ``-f kernel.json`` argument is detected and ignored.  For example:

    sage_polyhedron_example('A', 2, 2, 'D4', stage=0)
    generate_one_csv('A', 2, 2, 'D4', 'A2_l2_full_stages.csv')

The file is intentionally standalone: it contains the Hernandez--Leclerc seed
constructor, exact cluster-variable/F-polynomial enumeration, recursive facet
test, stage-membership export, and a Sage Polyhedron demonstration.

All arithmetic in the enumerator is exact.  In finite type, a random walk may be
used only as an efficient way to encounter the known finite set of g-vectors.  The
known finite-type cluster-variable count is the exhaustion certificate.  Expensive
F-polynomial and highest l-weight mutation is performed only when a new g-vector
is first encountered.  The optional ``--verify-random-seed`` flag independently
repeats the enumeration with a second random mutation walk and checks the entire
exact table (g-vectors, F-polynomials, highest l-weights, and recursive stages).

The Polyhedron demonstration is only an independent human-readable check; the
production facet test uses the exact exposed-face rank criterion and never floating
point arithmetic.

Sage compatibility: values passed to Python standard-library ``Fraction`` and
``random.seed`` are explicitly converted to native Python integers.  This avoids
Sage-preparser ``Integer`` incompatibilities when the file is loaded as ``.sage``.
""" 

import math
import numpy as np
import networkx as nx


def initial_exchange_matrix(typ, rank, ell):
    """Construct the exchange matrix and mutable/frozen indices."""
    typ=typ.upper(); n=rank; l=ell
    if typ=='A':
        p1=n*(l+1); M=np.zeros((p1,p1),dtype=int)
        for i in range(n):
            for j in range(l):
                t=i*(l+1)+j; M[t+1,t]=1; M[t,t+1]=-1
        for j in range(l+1):
            for i in range(n-1):
                a=i*(l+1)+j; b=(i+1)*(l+1)+j; M[a,b]=-1; M[b,a]=1
        for j in range(l):
            for i in range(n-1):
                a=(i+1)*(l+1)+j+1; b=i*(l+1)+j; M[a,b]=-1; M[b,a]=1
        frozen=[i*(l+1)+l for i in range(n)]
    elif typ=='D':
        p1=n*(l+1); M=np.zeros((p1,p1),dtype=int)
        for i in range(n):
            for j in range(l):
                a=i*(l+1)+j; M[a+1,a]=1; M[a,a+1]=-1
        for j in range(l+1):
            for i in range(n-2):
                a=i*(l+1)+j; b=(i+1)*(l+1)+j; M[a,b]=-1; M[b,a]=1
        for j in range(l):
            for i in range(n-2):
                a=(i+1)*(l+1)+j+1; b=i*(l+1)+j; M[a,b]=-1; M[b,a]=1
        i=n-3
        for j in range(l+1):
            a=i*(l+1)+j; b=(i+2)*(l+1)+j; M[a,b]=-1; M[b,a]=1
        for j in range(l):
            a=(i+2)*(l+1)+j+1; b=i*(l+1)+j; M[a,b]=-1; M[b,a]=1
        frozen=[i*(l+1)+l for i in range(n)]
    elif typ=='E':
        p1=n*(l+1); M=np.zeros((p1,p1),dtype=int)
        for i in range(n):
            for j in range(l):
                a=i*(l+1)+j; M[a+1,a]=1; M[a,a+1]=-1
        for j in range(l+1):
            for i in range(3):
                a=(i+1)*(l+1)+j; b=i*(l+1)+j; M[a,b]=1; M[b,a]=-1
        i=4
        for j in range(l+1):
            a=i*(l+1)+j; b=(i-2)*(l+1)+j; M[a,b]=1; M[b,a]=-1
        for j in range(l+1):
            for i in range(5,n):
                a=i*(l+1)+j; b=(i-1)*(l+1)+j; M[a,b]=1; M[b,a]=-1
        for j in range(l):
            for i in list(range(3))+list(range(4,n-1)):
                a=i*(l+1)+j; b=(i+1)*(l+1)+j+1; M[a,b]=1; M[b,a]=-1
        i=2
        for j in range(l):
            a=i*(l+1)+j; b=(i+2)*(l+1)+j+1; M[a,b]=1; M[b,a]=-1
        frozen=[i*l+i-1 for i in range(1,n+1)]
    else:
        raise ValueError(typ)
    mutable=[i for i in range(p1) if i not in set(frozen)]
    return M, mutable, frozen


def principal_part(typ, rank, ell):
    B, mut, fro = initial_exchange_matrix(typ,rank,ell)
    return B[np.ix_(mut,mut)], mut, fro


def mutate(B,k):
    B=np.asarray(B,dtype=int); n=B.shape[0]
    C=B.copy()
    for i in range(n):
        for j in range(n):
            if i==k or j==k:
                C[i,j]=-B[i,j]
            else:
                C[i,j]=B[i,j]+(abs(B[i,k])*B[k,j]+B[i,k]*abs(B[k,j]))//2
    return C


def underlying_graph(B):
    B=np.asarray(B); n=B.shape[0]; G=nx.Graph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in range(i+1,n):
            if B[i,j] or B[j,i]:
                G.add_edge(i,j,weight=max(abs(int(B[i,j])),abs(int(B[j,i]))))
    return G


def is_acyclic_orientation(B):
    n=B.shape[0]; D=nx.DiGraph(); D.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if B[i,j]>0: D.add_edge(i,j)
    return nx.is_directed_acyclic_graph(D)


def dynkin_graph_A(n): return nx.path_graph(n)
def dynkin_graph_D(n):
    G=nx.Graph();G.add_nodes_from(range(n))
    for i in range(n-3): G.add_edge(i,i+1)
    G.add_edge(n-3,n-2);G.add_edge(n-3,n-1); return G

def dynkin_graph_E(n):
    G=nx.Graph();G.add_nodes_from(range(n))
    for i in range(n-2): G.add_edge(i,i+1)
    G.add_edge(2,n-1);return G


def identify_simply_laced_dynkin_graph(G):
    comps=[]
    for nodes in nx.connected_components(G):
        H=G.subgraph(nodes).copy(); r=len(nodes); found=None
        if any(d.get('weight',1)!=1 for *_,d in H.edges(data=True)): return None
        cand=[('A'+str(r),dynkin_graph_A(r))]
        if r>=4: cand.append(('D'+str(r),dynkin_graph_D(r)))
        if r in (6,7,8): cand.append(('E'+str(r),dynkin_graph_E(r)))
        for name,K in cand:
            if nx.is_isomorphic(H,K): found=name;break
        if found is None:return None
        comps.append(found)
    return ' x '.join(sorted(comps))


def acyclic_dynkin_type(B):
    if not is_acyclic_orientation(B): return None
    return identify_simply_laced_dynkin_graph(underlying_graph(B))

# ---- exact finite enumerator ----
#!/usr/bin/env python3
"""Exact finite-type enumerator for the Hernandez--Leclerc seeds used in the
prime-Newton project.

The seed conventions are specified by the initial exchange matrices below.

For a finite mutation class the program enumerates all mutable cluster variables,
tracking
  * principal-coefficient g-vectors,
  * F-polynomials (as exact integer polynomials),
  * highest l-weight monomials in Y_{i,s}, using the same dominance choice as
    the initial seed.

It can then test candidate cluster g-rays for being facet normals of a Minkowski
sum of F-polynomial Newton polytopes without explicitly constructing the full
Minkowski sum: a ray is a facet normal iff the sum of the exposed-face direction
spaces has rank r-1.

This file is intended as a reproducible exact companion to the LaTeX manuscript.
"""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import argparse, csv, math, os, sys
from typing import Dict, Iterable, List, Tuple

import numpy as np
import sympy as sp


Exp = Tuple[int, ...]
Poly = Dict[Exp, int]
YMon = Tuple[Tuple[int, int], ...]


def distance_half(i: int, typ: str, rank: int) -> int:
    """All roots have equal length in the ADE cases considered here."""
    if typ.upper() not in ('A','D','E'):
        raise ValueError(typ)
    return 1


def kr_monomial(i: int, s: int, k: int, typ: str, rank: int) -> YMon:
    d=distance_half(i,typ,rank)
    return tuple(sorted((i,s-2*j*d) for j in range(k)))


def initial_y_monomials(typ: str, rank: int, ell: int) -> List[YMon]:
    typ=typ.upper(); n=rank; l=ell; out=[]
    if typ=='A':
        for i in range(1,n+1):
            for j in range(l+1): out.append(kr_monomial(i,i-2,j+1,typ,n))
    elif typ=='D':
        for i in range(1,n):
            for j in range(l+1): out.append(kr_monomial(i,i-2,j+1,typ,n))
        i=n
        for j in range(l+1): out.append(kr_monomial(i,i-3,j+1,typ,n))
    elif typ=='E':
        xi=[-1,0,1,2]
        for i,s in zip([1,3,4,2],xi):
            for j in range(l+1): out.append(kr_monomial(i,s,j+1,typ,n))
        for i in range(5,n+1):
            for j in range(l+1): out.append(kr_monomial(i,i-3,j+1,typ,n))
    else: raise ValueError(typ)
    return out


def cartan_matrix(typ: str, n: int) -> sp.Matrix:
    typ=typ.upper(); C=sp.zeros(n)
    for i in range(n): C[i,i]=2
    if typ=='A':
        for i in range(n-1): C[i,i+1]=C[i+1,i]=-1
    elif typ=='D':
        for i in range(n-3): C[i,i+1]=C[i+1,i]=-1
        C[n-3,n-2]=C[n-2,n-3]=-1; C[n-3,n-1]=C[n-1,n-3]=-1
    elif typ=='E':
        # Node ordering: 1-3-4-2 is a chain, node 5 attaches to 4,
        # then 5-6-... . Translate its simple-root labels to 0-based matrix.
        # Edges in labels: (1,3),(3,4),(4,2),(4,5),(5,6),... .
        edges=[(1,3),(3,4),(4,2),(4,5)] + [(i,i+1) for i in range(5,n)]
        for a,b in edges:
            C[a-1,b-1]=C[b-1,a-1]=-1
    else: raise ValueError(typ)
    return C


def ymon_counter(m: YMon) -> Counter:
    return Counter(m)

def counter_to_ymon(c: Counter) -> YMon:
    if any(v<0 for v in c.values()):
        raise ValueError(f'negative Y exponent after exchange: {c}')
    a=[]
    for x,v in c.items(): a.extend([x]*v)
    return tuple(sorted(a))

def ymon_mul_power(acc: Counter, m: YMon, p: int):
    if p:
        cm=Counter(m)
        for x,v in cm.items(): acc[x]+=p*v

def ymon_weight(m: YMon, rank: int) -> sp.Matrix:
    w=[0]*rank
    for i,_ in m: w[i-1]+=1
    return sp.Matrix(w)

def dominates(m1: YMon, m2: YMon, typ: str, rank: int) -> bool:
    diff=ymon_weight(m1,rank)-ymon_weight(m2,rank)
    coeff=cartan_matrix(typ,rank).inv()*diff
    return all(x>=0 for x in coeff)


def mutate_ice(Bice: np.ndarray, mutable_rows: List[int], k: int) -> np.ndarray:
    """Mutate an extended matrix with all ice rows and mutable columns."""
    B=np.asarray(Bice,dtype=int); m,r=B.shape; C=B.copy(); rk=mutable_rows[k]
    for i in range(m):
        for j in range(r):
            if j==k or i==rk:
                C[i,j]=-B[i,j]
            else:
                C[i,j]=B[i,j]+(abs(B[i,k])*B[rk,j]+B[i,k]*abs(B[rk,j]))//2
    return C


def mutate_principal_extended(E: np.ndarray, k: int) -> np.ndarray:
    """Mutate [B;C] for principal coefficients (2r by r)."""
    r=E.shape[1]; B=np.asarray(E,dtype=int); C=B.copy()
    for i in range(2*r):
        for j in range(r):
            if j==k or i==k:
                C[i,j]=-B[i,j]
            else:
                C[i,j]=B[i,j]+(abs(B[i,k])*B[k,j]+B[i,k]*abs(B[k,j]))//2
    return C


def g_matrix_from_E(E: np.ndarray) -> np.ndarray:
    r=E.shape[1]; C=sp.Matrix(E[r:,:].tolist())
    G=C.inv().T
    return np.array(G.tolist(),dtype=int)


def p_one(r: int) -> Poly: return {(0,)*r:1}
def p_monomial(exp: Exp, coeff=1) -> Poly: return {tuple(exp):coeff}
def p_add(a: Poly,b: Poly)->Poly:
    c=dict(a)
    for e,v in b.items(): c[e]=c.get(e,0)+v
    return {e:v for e,v in c.items() if v}
def p_mul(a: Poly,b: Poly)->Poly:
    c={}
    for e,u in a.items():
        for f,v in b.items():
            g=tuple(x+y for x,y in zip(e,f)); c[g]=c.get(g,0)+u*v
    return c
def p_pow(a: Poly,n:int)->Poly:
    if n==0:return p_one(len(next(iter(a))))
    out=p_one(len(next(iter(a)))); base=a
    while n:
        if n&1:out=p_mul(out,base)
        n//=2
        if n:base=p_mul(base,base)
    return out

def p_shift(a:Poly,shift:Exp)->Poly:
    return {tuple(x+y for x,y in zip(e,shift)):v for e,v in a.items()}

def p_div_exact(num: Poly, den: Poly, ys) -> Poly:
    if len(den)==1 and next(iter(den))==(0,)*len(ys) and next(iter(den.values()))==1: return num
    def expr(p):
        out=0
        for e,c in p.items():
            term=sp.Integer(c)
            for y,a in zip(ys,e): term*=y**a
            out+=term
        return sp.Poly(out,*ys,domain=sp.ZZ)
    q,rem=sp.div(expr(num),expr(den),domain=sp.ZZ)
    if not rem.is_zero: raise ArithmeticError('F-polynomial division not exact')
    out={tuple(mon):int(co) for mon,co in q.terms()}
    return out


def poly_to_string(p: Poly, var='y') -> str:
    terms=[]
    for e,c in sorted(p.items(), key=lambda z:(sum(z[0]),z[0])):
        fac=[]
        if c!=1 or all(a==0 for a in e): fac.append(str(c))
        for i,a in enumerate(e,1):
            if a==1: fac.append(f'{var}{i}')
            elif a: fac.append(f'{var}{i}^{a}')
        terms.append('*'.join(fac) if fac else '1')
    return ' + '.join(terms)


def monomial_to_string(m:YMon)->str:
    if not m:return '1'
    c=Counter(m); bits=[]
    for (i,s),a in sorted(c.items()):
        y=f'Y_{{{i},{s}}}'
        bits.append(y if a==1 else y+f'^{{{a}}}')
    return ''.join(bits)


def parse_g_vector(text):
    text=text.strip().strip('()[]')
    if not text: return tuple()
    return tuple(int(x.strip()) for x in text.split(',') if x.strip())


def parse_poly_string(text, r):
    """Parse the exact textual F-polynomial format emitted by this program."""
    import re
    out={}
    for raw in text.strip().split(' + '):
        raw=raw.strip()
        if not raw: continue
        exp=[0]*r; coeff=1
        for fac in raw.split('*'):
            fac=fac.strip()
            m=re.fullmatch(r'y(\d+)(?:\^(\d+))?',fac)
            if m:
                i=int(m.group(1))-1; a=int(m.group(2) or 1)
                if not (0<=i<r): raise ValueError(f'bad variable {fac} for rank {r}')
                exp[i]+=a
            else:
                coeff*=int(fac)
        e=tuple(exp); out[e]=out.get(e,0)+coeff
    return {e:c for e,c in out.items() if c}


def parse_highest_l_weight(text):
    import re
    text=text.strip()
    if text=='1' or not text: return tuple()
    pat=re.compile(r'Y_\{(-?\d+),(-?\d+)\}(?:\^\{(\d+)\})?')
    pos=0; out=[]
    for m in pat.finditer(text):
        if text[pos:m.start()].strip():
            raise ValueError(f'cannot parse highest l-weight near {text[pos:m.start()]}')
        i,s,a=int(m.group(1)),int(m.group(2)),int(m.group(3) or 1)
        out.extend([(i,s)]*a); pos=m.end()
    if text[pos:].strip(): raise ValueError(f'cannot parse highest l-weight tail {text[pos:]}')
    return tuple(sorted(out))


def load_exact_csv(path):
    """Load an existing exact variable table and avoid repeating a mutation walk."""
    V={}
    with open(path,newline='') as fh:
        rd=csv.DictReader(fh)
        for row in rd:
            g=parse_g_vector(row['g_vector']); r=len(g)
            V[g]=VariableData(g,parse_poly_string(row['F_polynomial'],r),
                              parse_highest_l_weight(row['highest_l_weight']))
    if not V: raise ValueError(f'no variables read from {path}')
    return V

@dataclass
class VariableData:
    g: Tuple[int,...]
    F: Poly
    highest: YMon

@dataclass
class SeedState:
    E: np.ndarray                 # principal coefficients [B;C]
    Bice: np.ndarray              # extended exchange matrix
    gs: Tuple[Tuple[int,...],...]


def enumerate_finite_cluster(typ:str, rank:int, ell:int, max_seeds:int=200000):
    M, mutable, frozen = initial_exchange_matrix(typ,rank,ell)
    all_mons=initial_y_monomials(typ,rank,ell)
    if len(all_mons)!=M.shape[0]:
        raise ValueError(f'initial monomial count {len(all_mons)} != vertices {M.shape[0]}')
    B0=-M[np.ix_(mutable,mutable)]
    r=len(mutable); E0=np.vstack([B0,np.eye(r,dtype=int)])
    G0=g_matrix_from_E(E0)
    gs0=tuple(tuple(int(x) for x in G0[:,j]) for j in range(r))
    ys=sp.symbols('y1:'+str(r+1))
    variables: Dict[Tuple[int,...],VariableData]={}
    for j,g in enumerate(gs0):
        variables[g]=VariableData(g,p_one(r),all_mons[mutable[j]])
    Bice0=M[:,mutable].copy()
    q=deque([SeedState(E0,Bice0,gs0)])
    seen={E0.tobytes()}
    seed_count=0
    while q:
        st=q.popleft(); seed_count+=1
        if seed_count>max_seeds: raise RuntimeError('seed limit exceeded; mutation class may be infinite')
        r=len(st.gs); B=st.E[:r,:]; C=st.E[r:,:]
        # current all row monomials
        row_mons=list(all_mons)
        for j,g in enumerate(st.gs): row_mons[mutable[j]]=variables[g].highest
        for k in range(r):
            # F recurrence before mutation
            pos_shift=tuple(max(int(C[j,k]),0) for j in range(r))
            neg_shift=tuple(max(-int(C[j,k]),0) for j in range(r))
            pos=p_monomial(pos_shift); neg=p_monomial(neg_shift)
            for i,g in enumerate(st.gs):
                b=int(B[i,k]); Fi=variables[g].F
                if b>0: pos=p_mul(pos,p_pow(Fi,b))
                elif b<0: neg=p_mul(neg,p_pow(Fi,-b))
            numerator=p_add(pos,neg)
            Fnew=p_div_exact(numerator,variables[st.gs[k]].F,ys)

            # highest l-weight mutation
            cp=Counter(); cm=Counter()
            for row,b in enumerate(st.Bice[:,k]):
                b=int(b)
                if b>0: ymon_mul_power(cp,row_mons[row],b)
                elif b<0: ymon_mul_power(cm,row_mons[row],-b)
            mp=counter_to_ymon(cp); mm=counter_to_ymon(cm)
            chosen=cp if dominates(mp,mm,typ,rank) else cm
            chosen=chosen-Counter(row_mons[mutable[k]])
            mnew=counter_to_ymon(chosen)

            Enew=mutate_principal_extended(st.E,k)
            Gnew=g_matrix_from_E(Enew)
            gsnew=tuple(tuple(int(x) for x in Gnew[:,j]) for j in range(r))
            gnew=gsnew[k]
            if gnew not in variables:
                variables[gnew]=VariableData(gnew,Fnew,mnew)
            else:
                # path-independence checks
                if variables[gnew].F!=Fnew:
                    raise AssertionError(f'F-polynomial path mismatch for {gnew}')
                if variables[gnew].highest!=mnew:
                    raise AssertionError(f'highest monomial path mismatch for {gnew}: {variables[gnew].highest} != {mnew}')
            Bicenew=mutate_ice(st.Bice,mutable,k)
            key=Enew.tobytes()
            if key not in seen:
                seen.add(key); q.append(SeedState(Enew,Bicenew,gsnew))
    return variables, seed_count, mutable, frozen


def is_kr_monomial(m:YMon, typ:str, rank:int)->bool:
    if not m:return False
    nodes={i for i,_ in m}
    if len(nodes)!=1:return False
    i=next(iter(nodes)); ss=sorted(s for _,s in m); d=distance_half(i,typ,rank)
    return all(ss[j+1]-ss[j]==2*d for j in range(len(ss)-1))


class _ExactRowBasis:
    """Small exact row-echelon basis over Q, optimized for ambient rank <= 8."""
    def __init__(self, dim):
        self.dim=dim
        self.rows={}

    def add(self, vec):
        v=[Fraction(int(x)) for x in vec]
        for pivot in sorted(self.rows):
            if v[pivot]:
                c=v[pivot]
                row=self.rows[pivot]
                v=[a-c*b for a,b in zip(v,row)]
        pivot=next((i for i,a in enumerate(v) if a),None)
        if pivot is None:
            return False
        c=v[pivot]
        v=[a/c for a in v]
        self.rows[pivot]=v
        return True

    @property
    def rank(self):
        return len(self.rows)


def exposed_face_basis(F: Poly, normal: Tuple[int,...]):
    """Return an exact independent basis for the direction space of one exposed face."""
    supp=list(F.keys())
    vals=[sum(a*b for a,b in zip(normal,e)) for e in supp]
    h=max(vals)
    face=[e for e,v in zip(supp,vals) if v==h]
    if len(face)<=1:
        return ()
    base=face[0]; B=_ExactRowBasis(len(normal)); out=[]
    for x in face[1:]:
        d=tuple(a-b for a,b in zip(x,base))
        if B.add(d): out.append(d)
    return tuple(out)


def face_direction_rank(Fs: Iterable[Poly], normal: Tuple[int,...]) -> int:
    """Exact exposed-face direction rank without a large symbolic matrix."""
    r=len(normal); B=_ExactRowBasis(r)
    for F in Fs:
        for d in exposed_face_basis(F,normal):
            B.add(d)
            if B.rank==r:
                return r
    return B.rank


def primitive(v:Tuple[int,...])->Tuple[int,...]:
    g=0
    for x in v:g=math.gcd(g,abs(int(x)))
    if g==0:return v
    return tuple(int(x)//g for x in v)


def facet_variables_for_collection(variables:Dict[Tuple[int,...],VariableData],
                                   collection:Iterable[Tuple[int,...]],
                                   face_cache=None) -> List[Tuple[int,...]]:
    """Exact facet test with a cache of exposed-face direction bases."""
    collection=list(collection); r=len(next(iter(variables)))
    if face_cache is None: face_cache={}
    out=[]
    for g in variables:
        if primitive(g)!=g: continue
        B=_ExactRowBasis(r)
        for fg in collection:
            key=(fg,g)
            dirs=face_cache.get(key)
            if dirs is None:
                dirs=exposed_face_basis(variables[fg].F,g)
                face_cache[key]=dirs
            for d in dirs:
                B.add(d)
                if B.rank==r: break
            if B.rank==r: break
        if B.rank==r-1:
            out.append(g)
    return sorted(out)


def recursive_facets(typ:str,rank:int,ell:int,variables, max_steps=20):
    M0=sorted(g for g,v in variables.items() if is_kr_monomial(v.highest,typ,rank))
    stages=[M0]; face_cache={}
    for d in range(max_steps):
        nxt=facet_variables_for_collection(variables,stages[-1],face_cache)
        stages.append(nxt)
        if nxt==stages[-2]: break
    return stages



def enumerate_random_until(typ:str, rank:int, ell:int, expected_count:int,
                           max_steps:int=500000, seed:int=1):
    """Random walk on the exchange graph, stopping once the known finite-type
    number of mutable cluster variables has been reached.  Since the cluster
    type supplies the exact expected number, reaching it is an exhaustive
    certificate for the variable list, while avoiding enumeration of every
    labelled seed (important in E7/E8)."""
    import random
    M, mutable, frozen = initial_exchange_matrix(typ,rank,ell)
    all_mons=initial_y_monomials(typ,rank,ell)
    if len(all_mons)!=M.shape[0]:
        raise ValueError(f'initial monomial count {len(all_mons)} != vertices {M.shape[0]}')
    r=len(mutable); B0=-M[np.ix_(mutable,mutable)]
    E=np.vstack([B0,np.eye(r,dtype=int)])
    G=g_matrix_from_E(E)
    gs=tuple(tuple(int(x) for x in G[:,j]) for j in range(r))
    ys=sp.symbols('y1:'+str(r+1))
    V={g:VariableData(g,p_one(r),all_mons[mutable[j]]) for j,g in enumerate(gs)}
    Bice=M[:,mutable].copy(); random.seed(int(seed)); last=None
    for step in range(max_steps):
        if len(V)>=expected_count:
            return V,step,mutable,frozen
        k=random.randrange(r)
        if r>1 and k==last:
            continue
        last=k
        B=E[:r,:]; C=E[r:,:]
        # Determine the mutated g-vector first.  In a finite random walk most
        # mutations revisit already known variables; avoid recomputing their
        # often very large F-polynomials and highest l-weights.
        Enew=mutate_principal_extended(E,k); Gnew=g_matrix_from_E(Enew)
        gsnew=tuple(tuple(int(x) for x in Gnew[:,j]) for j in range(r))
        gnew=gsnew[k]
        if gnew not in V:
            row_mons=list(all_mons)
            for j,g in enumerate(gs): row_mons[mutable[j]]=V[g].highest
            pos=p_monomial(tuple(max(int(C[j,k]),0) for j in range(r)))
            neg=p_monomial(tuple(max(-int(C[j,k]),0) for j in range(r)))
            for i,g in enumerate(gs):
                b=int(B[i,k]); Fi=V[g].F
                if b>0: pos=p_mul(pos,p_pow(Fi,b))
                elif b<0: neg=p_mul(neg,p_pow(Fi,-b))
            Fnew=p_div_exact(p_add(pos,neg),V[gs[k]].F,ys)
            cp=Counter(); cm=Counter()
            for row,b in enumerate(Bice[:,k]):
                b=int(b)
                if b>0: ymon_mul_power(cp,row_mons[row],b)
                elif b<0: ymon_mul_power(cm,row_mons[row],-b)
            mp=counter_to_ymon(cp); mm=counter_to_ymon(cm)
            chosen=cp if dominates(mp,mm,typ,rank) else cm
            chosen=chosen-Counter(row_mons[mutable[k]])
            mnew=counter_to_ymon(chosen)
            V[gnew]=VariableData(gnew,Fnew,mnew)
        Bice=mutate_ice(Bice,mutable,k); E=Enew; gs=gsnew
    raise RuntimeError(f'did not reach {expected_count} variables; found {len(V)}')


def finite_cluster_variable_count(cluster_type:str)->int:
    """Number of mutable cluster variables for products of ADE types, e.g.
    'A2 x A3', 'D5', 'E6'."""
    total=0
    for factor in [x.strip() for x in cluster_type.split('x')]:
        t=factor[0].upper(); r=int(factor[1:])
        if t=='A': total += r*(r+3)//2
        elif t=='D': total += r*r
        elif t=='E': total += {6:42,7:70,8:128}[r]
        else: raise ValueError(factor)
    return total

def export_csv(path, variables, stages=None):
    stage_of={}
    if stages:
        for d,S in enumerate(stages):
            for g in S: stage_of.setdefault(g,d)
    with open(path,'w',newline='') as f:
        w=csv.writer(f); w.writerow(['g_vector','highest_l_weight','F_polynomial','first_recursive_stage'])
        for g in sorted(variables):
            v=variables[g]
            w.writerow([str(g),monomial_to_string(v.highest),poly_to_string(v.F),stage_of.get(g,'')])




def export_csv_all_stages(path, typ, rank, ell, variables, stages, cluster_type=''):
    """Export one row per module and record membership in every recursive stage."""
    stage_sets=[set(S) for S in stages]
    first={}
    for d,S in enumerate(stage_sets):
        for g in S:
            first.setdefault(g,d)
    headers=['type','rank','ell','cluster_type','g_vector','highest_l_weight',
             'F_polynomial','first_recursive_stage','stage_membership']
    headers += [f'stage_{d}' for d in range(len(stage_sets))]
    with open(path,'w',newline='') as fh:
        w=csv.writer(fh); w.writerow(headers)
        for g in sorted(variables):
            v=variables[g]
            memb=[d for d,S in enumerate(stage_sets) if g in S]
            row=[typ.upper(),rank,ell,cluster_type,str(g),monomial_to_string(v.highest),
                 poly_to_string(v.F),first.get(g,''),';'.join(map(str,memb))]
            row += [1 if g in S else 0 for S in stage_sets]
            w.writerow(row)


def stage_summary(stages):
    return [len(S) for S in stages]


def sage_polyhedron_example(typ='A', rank=2, ell=2, cluster_type='D4', stage=0,
                             random_seed=1):
    """Construct one recursive Newton polytope in Sage and recover a facet module.

    For a small finite window (default A2, ell=2), this function:
      1. enumerates all cluster variables exactly;
      2. forms the product of F-polynomials in M^(stage);
      3. constructs its Newton polytope with Sage ``Polyhedron``;
      4. finds a primitive recursive facet normal using the exact rank test;
      5. prints the corresponding highest l-weight monomial.

    The Sage inequality convention is used only for display; the accepted facet
    normal is certified by ``face_direction_rank == r-1``.
    """
    try:
        from sage.all import Polyhedron, vector, ZZ
    except Exception as exc:
        raise RuntimeError('This example must be run inside SageMath.') from exc
    expected=finite_cluster_variable_count(cluster_type)
    V,steps,mutable,frozen=enumerate_random_until(
        typ,rank,ell,expected,seed=random_seed)
    stages=recursive_facets(typ,rank,ell,V)
    if stage<0 or stage>=len(stages)-1:
        raise ValueError(f'stage must lie in 0..{len(stages)-2}')
    r=len(mutable)
    prod=p_one(r)
    for g in stages[stage]:
        prod=p_mul(prod,V[g].F)
    verts=[vector(ZZ,e) for e in prod.keys()]
    P=Polyhedron(vertices=verts)
    Fs=[V[g].F for g in stages[stage]]
    candidates=[]
    for g in V:
        gp=primitive(g)
        if gp==g and face_direction_rank(Fs,g)==r-1:
            candidates.append(g)
    if not candidates:
        raise RuntimeError('No recursive facet normal found.')
    g=candidates[0]
    face_pts=[]
    h=max(sum(a*b for a,b in zip(g,e)) for e in prod)
    for e in prod:
        if sum(a*b for a,b in zip(g,e))==h:
            face_pts.append(vector(ZZ,e))
    F=Polyhedron(vertices=face_pts)
    print('window:',typ+str(rank),'ell=',ell,'cluster_type=',cluster_type)
    print('recursive stage:',stage,'stage sizes:',stage_summary(stages))
    print('Newton polytope dimension:',P.dimension(),'ambient dimension:',P.ambient_dim())
    print('chosen primitive facet normal g =',g)
    print('exposed face dimension:',F.dimension(),'expected:',r-1)
    print('corresponding highest l-weight =',monomial_to_string(V[g].highest))
    print('corresponding F-polynomial =',poly_to_string(V[g].F))
    return P,F,g,V[g]



def verify_independent_enumeration(typ, rank, ell, cluster_type, V, stages, seed):
    """Repeat a finite-type enumeration with an independent random walk.

    Equality is checked at the level of the complete exact variable dictionary and
    of every recursive stage, not merely at the level of cardinalities.
    """
    expected=finite_cluster_variable_count(cluster_type)
    V2,nsteps2,_,_=enumerate_random_until(typ,rank,ell,expected,seed=seed)
    if set(V)!=set(V2):
        raise AssertionError('independent enumeration produced different g-vector set')
    for g in V:
        if V[g].F!=V2[g].F:
            raise AssertionError(f'independent F-polynomial mismatch for {g}')
        if V[g].highest!=V2[g].highest:
            raise AssertionError(f'independent highest l-weight mismatch for {g}')
    stages2=recursive_facets(typ,rank,ell,V2)
    if len(stages)!=len(stages2) or any(set(A)!=set(B) for A,B in zip(stages,stages2)):
        raise AssertionError('independent recursive-stage mismatch')
    return nsteps2


PAPER_DATA_RECIPES = [
    # (Lie type, rank, ell, finite cluster type, output filename, random seed)
    ('A',2,2,'D4','A2_l2_full_stages.csv',1),
    ('A',2,3,'E6','A2_l3_full_stages.csv',1),
    ('A',3,2,'E6','A3_l2_full_stages.csv',1),
    ('A',2,4,'E8','A2_l4_full_stages.csv',1),
    ('A',4,2,'E8','A4_l2_full_stages.csv',1),
    ('D',4,1,'D4','D4_l1_full_stages.csv',1),
    ('D',5,1,'D5','D5_l1_full_stages.csv',1),
    ('D',6,1,'D6','D6_l1_full_stages.csv',1),
    ('D',7,1,'D7','D7_l1_full_stages.csv',1),
    ('D',8,1,'D8','D8_l1_full_stages.csv',1),
    ('E',6,1,'E6','E6_l1_full_stages.csv',1),
    ('E',7,1,'E7','E7_l1_full_stages.csv',1),
    ('E',8,1,'E8','E8_l1_full_stages.csv',1),
]


# Benchmark cases for the finite-cluster-type recursion.
MAIN_LEVEL_ONE_RECIPES = [r for r in PAPER_DATA_RECIPES if r[2] == 1]
AUXILIARY_HIGHER_LEVEL_RECIPES = [r for r in PAPER_DATA_RECIPES if r[2] > 1]


def generate_one_csv(typ, rank, ell, cluster_type, csv_path,
                     random_seed=1, verify_random_seed=None):
    """Generate one paper CSV *from the Hernandez--Leclerc seed*.

    This is the reproducible high-level entry point used by the paper.  It does
    not read a precomputed variable table.  Exhaustion is certified by the known
    number of cluster variables of the finite cluster type.  The returned CSV
    records exact g-vectors, highest l-weights, F-polynomials, and membership in
    every recursive Newton-polytope stage.

    Example (usable inside a Sage/Jupyter notebook after loading this file):

        generate_one_csv('A', 2, 2, 'D4', 'A2_l2_full_stages.csv')
    """
    expected=finite_cluster_variable_count(cluster_type)
    V,nsteps,mut,fro=enumerate_random_until(
        typ,rank,ell,expected,seed=random_seed)
    stages=recursive_facets(typ,rank,ell,V)
    if verify_random_seed is not None:
        verify_independent_enumeration(
            typ,rank,ell,cluster_type,V,stages,verify_random_seed)
    export_csv_all_stages(
        csv_path,typ,rank,ell,V,stages,cluster_type)
    print(f'wrote {csv_path}: variables={len(V)}, stage_sizes={stage_summary(stages)}, '
          f'random_steps={nsteps}')
    return V, stages


def generate_paper_csvs(output_dir='paper_data', verify=False):
    """Generate the complete finite-ADE CSV files with mutation certificates.

    The computation starts from the seed in every case. Set ``verify=True`` to
    repeat every finite-type enumeration with a second random mutation walk and
    compare the complete exact tables and all recursive stages.

    In a Sage/Jupyter notebook:

        generate_paper_csvs('paper_data', verify=False)

    From a terminal:

        python finite_ADE_newton_data.py --paper-data-dir paper_data
    """
    from pathlib import Path
    import tempfile
    import finite_ADE_newton_data_any_height_function as any_height
    import finite_ADE_cluster_mutations as mutation_program
    out_dir=Path(output_dir)
    out_dir.mkdir(parents=True,exist_ok=True)
    results=['Fixed-height finite ADE computations',
             'Each table contains exact F-polynomials and replay-verified mutation certificates.',
             'case | height function xi | cluster type | variables | stage sizes | d0', '']
    for typ,rank,ell,ctype,filename,seed in PAPER_DATA_RECIPES:
        xi=any_height.regression_against_old(typ,rank,ell)
        V,discovery,walk,_,_,_=any_height.mutate_walk(typ,rank,ell,xi,ctype,seed=seed)
        stages,d0=any_height.exact_stages(typ,rank,ell,V)
        if verify:
            W,_,_,_,_,_=any_height.mutate_walk(typ,rank,ell,xi,ctype,seed=seed+16)
            if V!=W or stages!=any_height.exact_stages(typ,rank,ell,W)[0]:
                raise AssertionError('independent exact regeneration differs')
        any_height.check_mutation_paths(typ,rank,ell,xi,discovery,walk)
        # Export the original table format, with mutation certificates appended.
        with tempfile.TemporaryDirectory(prefix='finite_ADE_') as temp:
            original=Path(temp)/filename
            export_csv_all_stages(original,typ,rank,ell,V,stages,ctype)
            out=out_dir/filename.replace('.csv','_with_mutations.csv')
            with original.open(newline='') as f, out.open('w',newline='') as h:
                reader=csv.DictReader(f)
                fields=reader.fieldnames+['mutation_path_1based','path_length','terminal_column_1based']
                writer=csv.DictWriter(h,fieldnames=fields);writer.writeheader()
                for row in reader:
                    g=parse_g_vector(row['g_vector']);step,col=discovery[g]
                    writer.writerow(dict(row,mutation_path_1based=' '.join(map(str,walk[:step])),path_length=step,terminal_column_1based=col))
        mutation_program.verify_one(typ,rank,ell,out)
        print(f'wrote {out}: variables={len(V)}, stage_sizes={stage_summary(stages)}, d0={d0}',flush=True)
        results.append(f'{typ}{rank}_l{ell} | {xi} | {ctype} | {len(V)} | {stage_summary(stages)} | {d0} | PASS')
    (out_dir/'fixed_height_results.txt').write_text('\n'.join(results)+'\n',encoding='utf-8')


def print_generation_recipes(script_name='finite_ADE_newton_data.py'):
    """Print copy-and-paste Sage commands that reproduce every supplied CSV."""
    print('# One-file-at-a-time commands (all start from the seed):')
    for typ,rank,ell,ctype,filename,seed in PAPER_DATA_RECIPES:
        status = 'level-one F-recursion' if ell == 1 else 'higher-level F-recursion'
        print(f'# [{status}]')
        print(f'python {script_name} {typ} {rank} {ell} --cluster-type {ctype} '
              f'--recursive --random-seed {seed} --csv {filename}')
    print('\n# Generate the entire paper data package:')
    print(f'python {script_name} --paper-data-dir paper_data')
    print('\n# Small Sage Polyhedron example:')
    print(f'sage -python {script_name} A 2 2 --cluster-type D4 --example --example-stage 0')



def run_self_test():
    """Run three small deterministic regression tests.

    These tests exercise rank one at higher level, the smallest isolated
    higher-level finite window, and a level-one D-type example.  They verify
    exact stage sizes; they do not require Sage Polyhedron.
    """
    tests = [
        ('A',1,3,'A3',[9,9]),
        ('A',2,2,'D4',[10,13,16,16]),
        ('D',4,1,'D4',[8,8,15,16,16]),
    ]
    for typ,rank,ell,ctype,expected_stages in tests:
        expected=finite_cluster_variable_count(ctype)
        V,_,_,_=enumerate_random_until(typ,rank,ell,expected,seed=1)
        stages=recursive_facets(typ,rank,ell,V)
        got=stage_summary(stages)
        if got != expected_stages:
            raise AssertionError(
                f'self-test failed for {(typ,rank,ell,ctype)}: {got} != {expected_stages}')
        print(f'PASS {(typ,rank,ell,ctype)} stage_sizes={got}')
    print('All finite-ADE regression tests passed.')

def notebook_examples():
    """Print the recommended commands after loading this file in Jupyter/Sage."""
    print("Example 1: sage_polyhedron_example('A',2,2,'D4',stage=0)")
    print("Example 2: generate_one_csv('A',2,2,'D4','A2_l2_full_stages.csv')")
    print("Example 3: generate_paper_csvs('paper_data', verify=False)")
    print("Example 4: run_self_test()")


def _running_under_ipykernel():
    """Detect the ``-f kernel.json`` execution mode used by Jupyter/IPython."""
    if 'ipykernel' in sys.modules:
        return True
    av=sys.argv[1:]
    return any(av[i]=='-f' and i+1<len(av) and av[i+1].endswith('.json')
               for i in range(len(av)))


def _strip_ipykernel_args(argv):
    """Remove only Jupyter's Jupyter ``-f <kernel.json>`` pair.

    Unknown ordinary CLI options remain errors; this function is not a blanket
    ``parse_known_args`` workaround.
    """
    out=[]; i=0
    while i<len(argv):
        if argv[i]=='-f' and i+1<len(argv) and str(argv[i+1]).endswith('.json'):
            i+=2
        else:
            out.append(argv[i]); i+=1
    return out


def main_sage(argv=None):
    if argv is None:
        argv=_strip_ipykernel_args(sys.argv[1:])
    ap=argparse.ArgumentParser(
        description='Exact finite simply-laced ADE Newton/F-polynomial recursion data generator.')
    ap.add_argument('type',nargs='?',default='A')
    ap.add_argument('rank',nargs='?',type=int,default=2)
    ap.add_argument('ell',nargs='?',type=int,default=2)
    ap.add_argument('--cluster-type')
    ap.add_argument('--csv')
    ap.add_argument('--input-exact-csv',help='read exact variable data and skip mutation enumeration')
    ap.add_argument('--recursive',action='store_true')
    ap.add_argument('--max-seeds',type=int,default=200000)
    ap.add_argument('--random-seed',type=int,default=1)
    ap.add_argument('--verify-random-seed',type=int,
                    help='repeat finite-type enumeration with this independent seed and compare the full exact table')
    ap.add_argument('--example',action='store_true',help='run the documented Sage Polyhedron example')
    ap.add_argument('--example-stage',type=int,default=0)
    ap.add_argument('--paper-data-dir',help='generate every finite-ADE benchmark CSV used in the paper into this directory')
    ap.add_argument('--verify-paper-data',action='store_true',
                    help='with --paper-data-dir, independently regenerate and compare every exact table')
    ap.add_argument('--show-recipes',action='store_true',
                    help='print the exact Sage commands used to generate the paper CSV files')
    ap.add_argument('--self-test',action='store_true',
                    help='run small exact regression tests and exit')
    a=ap.parse_args(argv)

    if a.show_recipes:
        print_generation_recipes()
        return
    if a.self_test:
        run_self_test()
        return
    if a.paper_data_dir:
        generate_paper_csvs(a.paper_data_dir,verify=a.verify_paper_data)
        return
    if a.example:
        ctype=a.cluster_type or 'D4'
        sage_polyhedron_example(a.type,a.rank,a.ell,ctype,a.example_stage,a.random_seed)
        return
    if a.input_exact_csv:
        V=load_exact_csv(a.input_exact_csv)
        mut=list(range(len(next(iter(V))))); fro=[]
        print(f'type={a.type}{a.rank}, ell={a.ell}, loaded_exact={a.input_exact_csv}, '
              f'mutable_rank={len(mut)}, cluster_variables={len(V)}')
        if a.cluster_type:
            expected=finite_cluster_variable_count(a.cluster_type)
            if len(V)!=expected:
                raise AssertionError(f'exact table has {len(V)} variables, expected {expected}')
    elif a.cluster_type:
        expected=finite_cluster_variable_count(a.cluster_type)
        V,nsteps,mut,fro=enumerate_random_until(
            a.type,a.rank,a.ell,expected,seed=a.random_seed)
        print(f'type={a.type}{a.rank}, ell={a.ell}, cluster_type={a.cluster_type}, '
              f'mutable_rank={len(mut)}, random_steps={nsteps}, cluster_variables={len(V)}')
    else:
        V,nseeds,mut,fro=enumerate_finite_cluster(
            a.type,a.rank,a.ell,a.max_seeds)
        print(f'type={a.type}{a.rank}, ell={a.ell}, mutable_rank={len(mut)}, '
              f'seeds={nseeds}, cluster_variables={len(V)}')
    stages=recursive_facets(a.type,a.rank,a.ell,V) if (a.recursive or a.csv) else None
    if stages is not None:
        for d,S in enumerate(stages):
            print(f'M_{d}: {len(S)} variables')
        print('stage sizes:',stage_summary(stages))
        print('union through stages:',len(set().union(*map(set,stages))))
    if a.verify_random_seed is not None:
        if a.input_exact_csv or not a.cluster_type:
            raise ValueError('--verify-random-seed requires direct finite-type enumeration with --cluster-type')
        if stages is None:
            stages=recursive_facets(a.type,a.rank,a.ell,V)
        nsteps2=verify_independent_enumeration(
            a.type,a.rank,a.ell,a.cluster_type,V,stages,a.verify_random_seed)
        print(f'independent verification seed={a.verify_random_seed}: exact table and all stages agree; random_steps={nsteps2}')
    if a.csv:
        export_csv_all_stages(a.csv,a.type,a.rank,a.ell,V,stages,a.cluster_type or '')
        print('wrote',a.csv)


if __name__=='__main__':
    if _running_under_ipykernel():
        # Jupyter supplies its own ``-f kernel.json`` argument.  Do not launch a
        # default enumeration merely because the file was loaded as a notebook.
        # All functions are now available in the notebook namespace.
        print('Jupyter/IPython kernel detected: functions loaded; no CLI job was started.')
        notebook_examples()
    else:
        main_sage()
