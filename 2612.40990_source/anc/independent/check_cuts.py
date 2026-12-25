"""Check of the octavic section, using divided-power input, exact identities and rational Groebner bases."""
from math import comb, prod, perm, gcd
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json
from sympy import symbols, QQ, GF, groebner
from sympy.polys.matrices import DomainMatrix

base=Path(__file__).resolve().parents[1]
cert=json.loads((base/'relations.json').read_text())
A=tuple(range(2,11))
E={int(w):{tuple(int(j,16) for j in m):a for m,a in terms.items()} for w,terms in cert['relations'].items()}
S=[1,1,3251404800,27530294722560000]+[2**(8*i-1)*3**((5*i-1)//2)*35**i for i in range(4,11)]
assert cert['scale']==S

# Coefficient i means binom(order,i) x_i. Contraction is a finite difference on shifted coefficient arrays.
def contract(a,b,r):
    m,n=len(a)-1,len(b)-1
    d=m+n-2*r
    out=[0]*(d+1)
    for i in range(m-r+1):
        for j in range(n-r+1):
            z=sum((-1)**k*comb(r,k)*a[i+k]*b[j+r-k] for k in range(r+1))
            out[i+j]+=comb(m-r,i)*comb(n-r,j)*z
    return [F(perm(m,r)*perm(n,r)*x,comb(d,i)) for i,x in enumerate(out)]

def evalJ(f):
    G,K=[contract(f,f,r) for r in (4,6)]
    H=contract(K,K,2)
    M,N,P,Q=(contract(a,b,4) for a in (f,G) for b in (K,H))
    return {d:contract(a,b,len(a)-1)[0] for d,(a,b) in enumerate([(f,f),(f,G),(K,K),(K,M),(K,H),(M,H),(P,H),(N,H),(Q,H)],2)}

pts=[]
t=71
for _ in range(119):
    f=[]
    for i in range(9):
        t=(t*48271)%2147483647
        f.append(t%9-4)
    Z={d:x/S[d] for d,x in evalJ(f).items()}
    assert all(x.denominator==1 for x in Z.values())
    pts.append({d:int(x) for d,x in Z.items()})
for i,ratio in enumerate([F(0),F(945,4)]):
    J=evalJ([F(int(j in (i,5+i)),comb(8,j)) for j in range(9)])
    assert not any(J[j] for j in [2,3,4,7,9]) and J[10]/J[5]**2==ratio
print('scales, integer values and exceptional ratios OK')
# From the classical octavic Hilbert series, separately from the weight-count formula.
dim=[int(i in (0,8,9,10,18)) for i in range(21)]
for d in range(2,8):
    for k in range(d,21): dim[k]+=dim[k-d]
D=GF(100003)
for w in [*A,*E]:
    M=[m for k in range(w//10,w//2+1) for m in combinations_with_replacement(A,k) if sum(m)==w]
    V=[[prod(pt[d] for d in m) for m in M] for pt in pts]
    if w in E:
        assert E[w].keys()<=set(M)
        c=[E[w].get(m,0) for m in M]
        assert all(sum(x*y for x,y in zip(row,c))==0 for row in V)
    rank=DomainMatrix.from_list(V,D).rank()
    assert rank==dim[w]
    print(w,rank,'relations',len(E.get(w,{})))
def subsets(U):
    for k in range(len(U)+1):
        yield from combinations(U,k)
def admissible(U):
    return all(a+b>10 or a+b in U for a in U for b in U)
def height(U):
    return max([0]+[b-sum(i%e==0 and i not in U for i in A) for e,b in [(1,6),(2,3),(3,2),(4,1),(5,1),(7,1)]])
H={U:height(U) for U in subsets(A) if admissible(U)}
Q={U:len(U)-h for U,h in H.items()}
assert len(H)==79
Y=dict(zip(A,symbols('z2:11')))
rec={}
for U,q in Q.items():
    if not q or any(v>=q and set(T)<set(U) for T,v in Q.items()): continue
    polys=[sum(a*prod(Y[i] for i in m) for m,a in rel.items() if set(m)<=set(U)) for rel in E.values()]
    B=groebner(polys,*[Y[i] for i in U],order='grevlex',domain=QQ)
    supp=[{j for j,k in zip(U,b.LM(order=B.order).exponents) if k} for b in B.polys]
    codim=next(len(T) for T in subsets(U) if all(s.intersection(T) for s in supp))
    assert codim==q
    rec[''.join(format(j,'X') for j in U)]=codim
print('rational Groebner codimensions',rec)
assert len(rec)==23 and rec==json.loads((base/'exact-checks.json').read_text())['minima']

import re
source=base/'identities.tex'
if not source.is_file() and base.name=='anc':
    source=base.parent/'identities.tex'
text=source.read_text(encoding='utf8')
text=text.replace(r'\mathtt{AA}','AA').replace(r'\mathtt A','A')
terms=0
survivors=set()
tests=0
for w,rel in E.items():
    part=text.split('E_{'+str(w)+'}=')[1].split('E_{')[0].split(r'\end{align*}')[0]
    pairs=re.findall(r'([+-]?\d+)\[([4-9A]+)\]',part)
    parsed={tuple(int(i,16) for i in m):int(c) for c,m in pairs}
    assert len(parsed)==len(pairs) and parsed=={m:a for m,a in rel.items() if min(m)>=4}
    terms+=len(parsed)
for s,q in rec.items():
    U=tuple(int(i,16) for i in s)
    for I in subsets(U):
        if not I: continue
        tests+=1
        if not any(sum(set(m)<=set(I) for m in rel)==1 for rel in E.values()):
            assert len(s)-q==1
            survivors.add(''.join(format(i,'X') for i in I))
print('TeX terms, support tests, surviving supports:',terms,tests,sorted(survivors))
assert (terms,tests)==(42,197)
assert sorted(survivors)==json.loads((base/'exact-checks.json').read_text())['survivors']
