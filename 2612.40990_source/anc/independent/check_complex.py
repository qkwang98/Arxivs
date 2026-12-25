"""Check the actual symmetrized products for seven complex test configurations.
Arithmetic in Z[w], w^2+w+1=0. No input files or dependencies.
"""
from collections import Counter
from itertools import permutations, product, combinations
from fractions import Fraction
from math import prod

class E(tuple):
    """a+b*w"""
    def __new__(cls,a,b=0):return tuple.__new__(cls,(a,b))
    def __add__(s,t):return E(s[0]+t[0],s[1]+t[1])
    def __sub__(s,t):return E(s[0]-t[0],s[1]-t[1])
    def __mul__(s,t):
        a,b=s
        c,d=t
        return E(a*c-b*d,a*d+b*c-b*d)
    def __bool__(s):return any(s)
    def __pow__(s,k):
        y=one
        while k:
            if k%2:y=y*s
            k//=2
            if k:s=s*s
        return y

one,zero,w=E(1),E(0),E(0,1)
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def support(q):return {i for i,x in enumerate(q) if x}
def coeff(D):
    a,b=D[:2]
    q=[one]
    for v in D[2:]:
        x,y=det(a,v),det(b,v)
        q=[p*x+t*y for p,t in zip(q+[zero],[zero]+q)]
    return q

def check(values,d):
    n=len(values)
    D=list(dict.fromkeys(values))
    counts=Counter(values)
    r=len(D)
    assert 2*max(counts.values())<n and d>=4*n**3 and n*d%2==0
    def order(x,y):return [x,y]+[z for z in D if z not in (x,y)]
    pairs=[(a,b,coeff(order(a,b))) for a,b in permutations(D,2)]
    U,a,b=next((support(q),a,b) for a,b,q in pairs
        if sum(Fraction(1,i) for i,v in enumerate(q) if not v)<1
        and not any(support(q)<support(t) for _,_,t in pairs))
    D=order(a,b)
    labels=list(range(r))+[i for i,x in enumerate(D) for _ in range(counts[x]-1)]
    V=[tuple(c*w**(i%3) for c in D[j]) for i,j in enumerate(labels)]
    q=coeff(D)
    # One vanishing test for each wrong ordered pair.
    rows={i:next(t for t in product(sorted(k for k in U if k<i),repeat=4)
                 if sum(t)==i) for i in sorted(U-{0,1})}
    def ratio(q,i):
        return q[i]*q[0]**3,prod((q[k] for k in rows[i]),start=one)
    delta=[0]*n
    edges=list(combinations(range(r),2))+[(i,j) for i in range(r,n) for j in range(r) if labels[i]!=j]
    for i,j in edges:delta[i]+=1;delta[j]+=1
    tests=[]
    for _,_,t in pairs:
        if U-support(t):
            i=min(U-support(t))
            tests.append((i,None))
            power=1
        else:
            assert U==support(t)
            i=next((i for i in rows if det(ratio(q,i),ratio(t,i))),None)
            if i is None:continue
            tests.append((i,ratio(t,i)))
            power=4
        delta[0]+=power*(r-2)-i
        delta[1]+=i
        for j in range(2,r):delta[j]+=power
    def chart(V,q,i):return q[1]*det(V[0],V[i]),q[0]*det(V[1],V[i])
    def frame(V,i):
        return det(V[0],V[i])*det(V[1],V[2]),det(V[1],V[i])*det(V[0],V[2])
    bad3=[chart(D,q,j) for j in range(3,r)]
    for j in range(r):delta[j]+=len(bad3)*((r-2) if j==0 else 2 if j==2 else 1)
    bad=[(i,frame(D,j)) for i in range(3,r) for j in range(3,r) if j!=i]
    for i,_ in bad:
        for j in (0,1,2,i):delta[j]+=1
    # Pair opposite residual units and group repeated brackets.
    units=[i for i in sorted(range(n),key=labels.__getitem__) for _ in range(d-delta[i])]
    assert max(delta)<=d and len(units)%2==0
    h=len(units)//2
    pad=Counter(zip(units[:h],units[h:]))
    assert all(labels[i]!=labels[j] for i,j in pad)
    vals=[]
    for P in permutations(V):
        acc=one
        for i,j in edges:
            acc=acc*det(P[i],P[j])
            if not acc:break
        if not acc:continue
        t=coeff(P[:r])
        for i,z in tests:
            acc=acc*(t[i] if z is None else det(ratio(t,i),z))
            if not acc:break
        if not acc:continue
        for z in bad3:acc=acc*det(chart(P,t,2),z)
        if not acc:continue
        for i,z in bad:acc=acc*det(frame(P,i),z)
        if not acc:continue
        for (i,j),k in pad.items():acc=acc*det(P[i],P[j])**k
        assert acc
        vals.append(acc)
    assert vals and len(set(vals))==1
    return n,sum(delta),d,len(vals)

if __name__=='__main__':
    A=[one,w,w**2]
    inf=(zero,one)
    def point(x):return inf if x is None else (one,x)
    cases=[[zero]+A,[zero]*2+A,[zero]*2+A+[None],[zero]*3+A+[None],
           [zero]+A+[None,E(2),E(3)],[zero]+A+[E(2)*x for x in A],
           [zero]+A+[E(2)*x for x in A]+[None]]
    print('n, total degree before padding, target per label, nonzero terms')
    for v in cases:
        row=check(list(map(point,v)),6*((4*len(v)**3+5)//6))
        print(row)
    print('Equal nonzero terms on all seven configurations.')
