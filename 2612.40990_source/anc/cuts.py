"""Finite certificate for all monoid cuts of the binary octavic ring.
Python 3.10+ standard library. All modular ranks are exact. See the proof note.
"""
from itertools import combinations
from functools import lru_cache
from math import gcd, prod, isqrt
import json
from octic import dims, mons, points, vector, ranks

GEN = tuple(range(2, 11))
FIX = {1: 6, 2: 3, 3: 2, 4: 1, 5: 1, 7: 1}
DIMS = dims(20)

def addclosure(gens, end):
    selected = {0}
    for i in range(1, end+1):
        if any(i-j in selected for j in gens):
            selected.add(i)
    return frozenset(selected-{0})

def atoms(T):
    return tuple(sorted(i for i in T if not any(i-j in T for j in T)))

def truncations():
    return sorted({addclosure([x for x in GEN if mask >> (x-2) & 1], 10)
                   for mask in range(512)}, key=lambda T: (len(T), sorted(T)))

def height(T):
    return max([0]+[b-sum(a % e == 0 and a not in T for a in GEN)
                    for e, b in FIX.items()])

def cuts():
    return {T: height(T) for T in truncations()}

def compressed():
    return {atoms(s): v for s, v in cuts().items() if v>0 and
            all(w < v for t, w in cuts().items() if t < s)}

def minima():
    c = {T: len(T)-h for T,h in cuts().items()}
    assert min(c.values()) >= 0
    return [(tuple(sorted(t)), q) for t, q in c.items()
            if q and all(a < q for s,a in c.items() if s < t)]

def relations(p,pts,s):
    # RREF of the evaluation matrix times the unknown coefficient column.
    ms=mons(s)
    A=[list(a) for a in zip(*(vector(pts,p,m) for m in ms))]
    i=0
    ix=[]
    for j in range(len(ms)):
        t=next((k for k in range(i,len(A)) if A[k][j]),None)
        if t is None: continue
        A[i],A[t]=A[t],A[i]
        u=pow(A[i][j],-1,p)
        A[i]=[(v*u)%p for v in A[i]]
        for k in range(len(A)):
            if k==i or not A[k][j]: continue
            b=A[k][j]
            A[k]=[(z-b*y)%p for z,y in zip(A[k],A[i])]
        ix.append(j)
        i+=1
    assert i==DIMS[s], (s,i,DIMS[s])
    for j in range(len(ms)):
        if j not in ix:
            yield {**{ms[t]:-A[k][j]%p for k,t in enumerate(ix) if A[k][j]}, ms[j]:1}

@lru_cache(None)
def multipliers(t,wt):
    if wt==0: return ((0,)*len(t),)
    if not t: return ()
    return tuple((i,)+r for i in range(wt//t[0]+1)
                 for r in multipliers(t[1:],wt-i*t[0]))

def eliminate(v,B,p):
    while v:
        m=max(v)
        c=v[m]
        if m not in B:
            B[m]={t:a*pow(c,-1,p)%p for t,a in v.items()}
            return m
        for n,a in B[m].items():
            z=(v.get(n,0)-a*c)%p
            if z: v[n]=z
            else: v.pop(n,None)
    return None

def codim_witness(t,q,rels,p):
    r=[(s,{tuple(m.count(i) for i in t):a for m,a in b.items() if set(m)<=set(t)})
        for s,b in rels]
    r=[(s,b) for s,b in r if b]
    leads=[]
    for d in range(16,121):
        B={}
        for s,f in r:
            if s>d: continue
            for u in multipliers(t,d-s):
                v={tuple(i+j for i,j in zip(u,m)):a for m,a in f.items()}
                lm=eliminate(v,B,p)
                if lm and not any(all(i<=j for i,j in zip(n,lm)) for n in leads):
                    leads.append(lm)
        if all(any(all(m[i]==0 for i in hit) for m in leads)
               for hit in combinations(range(len(t)),q-1)):
            # No set of q-1 variables hits every support.
            return {'U': t, 'codim': q, 'through': d, 'lm': leads}
    raise ArithmeticError((p,t,q,leads))

def check(p):
    assert p>=2 and all(p%i for i in range(2,isqrt(p)+1))
    full=ranks(p,1)
    assert all(x==y for x,y in full.values())
    pts=list(points(112,p))
    rels=[(s,r) for s in range(16,21) for r in relations(p,pts,s)]
    checks=[codim_witness(t,q,rels,p) for t,q in minima()]
    return dict(prime=p,explicit_ranks=full,
                relation_ranks={s:DIMS[s] for s in range(16,21)},
                relations=len(rels),witnesses=checks)

def verify():
    assert (len(cuts()),len(minima()),len(compressed()))==(79,23,28)
    rows=[dict(U=sorted(t),g=atoms(t),h=a) for t,a in cuts().items()]
    return dict(rows=rows,field_checks=[check(p) for p in (1009,10007)])

if __name__=='__main__':
    print(json.dumps(verify(),indent=1))
