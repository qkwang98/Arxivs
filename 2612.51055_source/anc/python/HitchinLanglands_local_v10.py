"""Checks of flag valuations, local Kummer degrees and wild unit densities.

Run with Python 3.10 or later, without optimisation. This checks the
arithmetic consequences. It does not assume an integral model of opers.
"""
from itertools import combinations, product
from math import gcd, comb, lcm
from collections import Counter


def order(x,p):
    if not x:
        return 10**6
    v=0
    while not x%p:
        x//=p
        v+=1
    return v


def flagtest():
    cases=0
    for ell,n in [(2,2),(2,4),(2,8),(2,16),(3,3),(3,9),(5,5),(7,7),(11,11)]:
        a=order(n,ell)
        for j in range(5):
            for I in combinations(range(1,n+j-1),j):
                indices=[i-c for c,i in enumerate(I)]
                d=sum(indices)%n
                val=sum(order(comb(n,i),ell) for i in indices)
                assert val==sum(a-order(i,ell) for i in indices)
                b=min(a,order(d,ell))
                val-=a-b
                assert val>=max(0,j-int(b<a))
                assert (val==0)==(indices==([d] if d else []))
                if d and indices==[d]:
                    assert (comb(n,d)//ell**(a-b)*(d//ell**b)-(-1)**(d-1))%ell==0
                cases+=1
    print("Prime-power flag lists through four defects:",cases)


def rotations():
    cases=0
    for n in range(2,10):
        data={}
        for k in range(1,n):
            sizes=Counter()
            for I in combinations(range(n),k):
                for d in range(1,n+1):
                    if all((x+d)%n in I for x in I):
                        sizes[d]+=1
                        break
            data[k]=sizes
        for k,h in product(data,repeat=2):
            D=n//gcd(n,k,h)
            for power in range(1,n+1):
                degrees={lcm(a,b)//gcd(lcm(a,b),power) for a in data[k] for b in data[h]}
                assert min(degrees)==gcd(*degrees)==D//gcd(D,power)
                cases+=1
    print("Two-point rotation and degree tests:",cases)
    for indices in [(2,),(1,1)]:
        n=6
        sheets=set(product(*(combinations(range(n),k) for k in indices)))
        counts=Counter()
        while sheets:
            I=next(iter(sheets))
            orbit={tuple(tuple(sorted((x+b)%n for x in J)) for J in I) for b in range(n)}
            sheets.difference_update(orbit)
            counts[len(orbit)]+=1
        disc=sum(c*(d-1+2*d*order(d,3)) for d,c in counts.items())
        assert disc==(42 if len(indices)==1 else 102)
        print("Rank six",indices,"orbits",dict(sorted(counts.items())),"discriminant exponent",disc)


def eisenstein_test():
    # z = 1 - zeta_3, z^2=3z-3. Every (3^a) is (z^(2a)).
    # For a>=2, the kernel of reduction on units is contained in cubes.
    for a in [2,3,4]:
        m=3**a
        def mul(x,y):
            u,v=x
            c,d=y
            return ((u*c-3*v*d)%m,(u*d+v*c+3*v*d)%m)
        units=[(i,j) for i in range(m) if i%3 for j in range(m)]
        cubes={mul(mul(x,x),x) for x in units}
        assert len(units)==27*len(cubes)
        print("Modulus",m,"units",len(units),"distinct unit cubes",len(cubes))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError('Run without -O.')
    flagtest()
    rotations()
    eisenstein_test()
