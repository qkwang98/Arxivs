"""Extra exact stress tests, independent of the octavic calculation.
Compares the filter in Section 2 with direct cross ratios. No random samples.
"""
from itertools import permutations,combinations,product
from collections import Counter
from math import prod,gcd,lcm
from fractions import Fraction as F
import json

def det(x,y):return x[0]*y[1]-x[1]*y[0]
def coord(a,b):
    g=gcd(a,b)
    assert g
    if a<0 or (a==0 and b<0):g=-g
    return (a//g,b//g)
def charts(D,a,b):
    return [(det(D[a],x),det(D[b],x))for x in D]
def coefficients(D,a,b):
    z=[1]
    for i,(x,y)in enumerate(charts(D,a,b)):
        if i in (a,b):continue
        z=[x*j+y*k for j,k in zip(z+[0],[0]+z)]
    assert z[0]*z[-1]
    return z
def sup(v):
    return frozenset(i for i,x in enumerate(v)if x)
def frame(D,a,b,c):
    x,y=charts(D,a,b)[c]
    return [coord(u*y,v*x)for u,v in charts(D,a,b)]
def stats(V,weights):
    r=len(V); n=sum(weights)
    assert max(weights)*2<n
    D=[(0,1)if v is None else(1,v)for v in V]
    I=range(r)
    Q={p:coefficients(D,*p)for p in permutations(I,2)}
    good=[p for p,u in Q.items()
            if sum(F(1,j) for j,x in enumerate(u) if not x)<1
            and not any(sup(u)<sup(z) for z in Q.values())]
    assert good
    a,b=good[0]
    ids=(a,b)+tuple(i for i in I if i not in (a,b))
    D=[D[i] for i in ids]
    weights=[weights[i]for i in ids]
    labels=list(I)+[i for i,w in enumerate(weights)for _ in range(w-1)]
    Q={p:coefficients(D,*p)for p in permutations(I,2)}
    ref=Q[0,1]
    U=sup(ref)
    eq={}
    for j in sorted(U-{0,1}):
        eq[j]=next(row for row in product(sorted(t for t in U if t<j),repeat=4) if sum(row)==j)
    def test(u):
        if U-sup(u):return False
        assert sup(u)==U
        for j,row in eq.items():
            if ref[j]*ref[0]**3*prod(u[k]for k in row)!=u[j]*u[0]**3*prod(ref[k]for k in row):return False
        return True
    def normalized(a,b):
        q=Q[a,b]
        return [coord(x*q[1],y*q[0]) for x,y in charts(D,a,b)]
    equivalent={p:normalized(*p)for p,u in Q.items()if test(u)}
    assert all(set(t)==set(equivalent[0,1])for t in equivalent.values())
    refchart=frame(D,0,1,2)
    table={p:frame(D,*p)for p in permutations(I,3)}
    def accept(p):
        a,b,c=p[:3]
        if (a,b) not in equivalent:return False
        if equivalent[a,b][c]!=equivalent[0,1][2]:return False
        return all(table[a,b,c][p[i]]==refchart[i]for i in range(3,r))
    pre={}
    syms=0
    for p in permutations(I):
        direct=all(table[p[:3]][p[i]]==refchart[i]for i in I)
        assert direct==accept(p)
        if direct:syms+=1
        pre[p]=direct
    labelled=[]
    # Identity classes can be repeated. All permutations of the input labels
    # are tested, independent of the cross-ratio checks on the directions.
    total=0
    for p in permutations(range(n)):
        total+=1
        if len({labels[j]for j in p[:r]})<r:continue
        if any(labels[p[i]]!=labels[p[labels[i]]]for i in range(r,n)):continue
        t=tuple(labels[j]for j in p[:r])
        if pre[t]:labelled.append(p)
    # Rational projective lifts with no extraction of square roots.
    # For surviving permutations check the actual scalar quotient after
    # determinant normalization and record its order in the examples.
    orders=set()
    def image(x,y,c,v):
        i=det(v,y)*det(x,c)
        j=det(x,v)*det(c,y)
        return i,j
    def apply(p,v):
        i,j=image(*D[:3],v)
        a,b,c=(D[labels[t]]for t in p[:3])
        return tuple(i*det(c,b)*u+j*det(a,c)*w for u,w in zip(a,b))
    for p in labelled:
        delta=det(apply(p,(1,0)),apply(p,(0,1)))
        scalar=F(1)
        for i,k in enumerate(p):
            x=apply(p,D[labels[i]])
            y=D[labels[k]]
            assert not det(x,y)
            scalar*=F(x[0],y[0])if y[0]else F(x[1],y[1])
        if n%2:
            phase=scalar**2/F(delta)**n
            assert abs(phase)==1
            orders.add(2 if phase==1 else 4)
        else:
            phase=scalar/F(delta)**(n//2)
            assert abs(phase)==1
            orders.add(1 if phase==1 else 2)
    assert labelled
    return dict(n=n,r=r,permutations=total,symmetries=syms,
                surviving=len(labelled),scalar_period=lcm(*orders),pairs=len(equivalent))

def check():
    cases=[
     ([None,0,1],[1,1,1]),
     ([None,0,1,-1],[1]*4),
     ([None,0,1,3,8],[1]*5),
     ([None,0,1,-1,2,-2],[1]*6),
     ([None,0,1,-1,2],[2,1,2,1,1]),
     ([None,0,1,2,4,8,9],[1]*7),
     ([None,0,1,2,3],[3,2,1,1,1]),
     ([None,0,1,-1,2,-2,3,-3],[1]*8),
     ([None,0,1],[4,3,2])]
    ans=[stats(*v)for v in cases]
    assert set(i['scalar_period']for i in ans)=={1,2,4}
    # Uniform estimate including the one-unit margin for odd n.
    for n in range(3,501):
        for r in range(3,n+1):
            T=(2*n-r)*(r-1)+8*(r-2)*r*(r-1)+2*(r-1)*(r-3)+4*(r-3)*(r-4)
            assert T<=8*n**3
            if n%2 and 2*r<=n+3:assert T<=4*n**3
    return ans
if __name__=='__main__':print(json.dumps(check(),indent=1))
