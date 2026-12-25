"""Finite arithmetic checks for parameter degrees. Python 3.10+ standard library."""
from math import gcd,factorial
import json

def count(n,t):
    # Maximum size of a single admissible weight residue.
    scales=2 if n%2 else 1
    v=[0]*(t*scales)
    for j in range(n+1):
        a=(n-2*j)//(2 if n%2==0 else 1)
        if gcd(a,t*scales)==1:v[a%(t*scales)]+=1
    return max(0,max(v)-1)

def formula(n,t):
    return (n-1)//t+int(t==2 and n%4==2)-int(n%4==0 and t>2 and t%2==0 and (n-2)%t==0)

def verify():
    tests=0
    for n in range(3,201):
        h=n//2
        if n%4==0 and n>=8:
            v=list(range(2,n-2))+[h-1,2*(n-1)]
            assert len(v)==n-2
        for t in range(2,n+3):
            tests+=1
            e=count(n,t)
            assert e==formula(n,t)
            if n%4==0 and n>=8:
                z=sum(x%t==0 for x in v)
                assert z>=e and (e==(n-1)//t or e==z)
    for h in range(4,121):
        # The even example. Enumerate the full residue expansion.
        f=h*h-h-1
        v=[factorial(2*h),f]
        for t in range(2,h):
            S={0}
            for _ in range(h//2):
                S|={(a+b)%t for a in S for b in (h,h+1)}
            assert f%t in S
            v.extend([next(x for x in range(f-f%t,0,-t) if x%h>x//h)]*2)
        assert min(v)>=f-(h//2)*(h+1)>0 and len(v)==2*h-2
        assert sum(x%h<=x//h for x in v)==1
        assert all(sum(x%t==0 for x in v)>=(2*h-1)//t+(t==2 and h%2==1) for t in range(2,2*h))
        if h<5:continue
        p=h-1;s=2*h//3;q=(p-1-s)//2
        w=[factorial(2*h+1)]*2
        for t in range(2,s+1):
            x=(p*(q+1)-1)//t*t
            assert q*(p+2)<x<p*(q+1)
            w.extend([2*x]*3)
        w.extend([2*(p*(q+1)-1)]*(2*h-1-len(w)))
        assert len(w)==2*h-1
        assert all(sum(x%(2*t)==0 for x in w)>=2*h//t for t in range(2,2*h+1))
    return {'orders_through':200,'weight_comparisons':tests,'lower_bound_h_max':120}

if __name__=='__main__':print(json.dumps(verify()))
