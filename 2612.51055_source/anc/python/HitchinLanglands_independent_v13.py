"""Independent checks for §§9.3 and 14 of the manuscript, using only Python standard libraries."""
from math import gcd, comb
from itertools import product
from functools import lru_cache
from fractions import Fraction as F

def directly(n,d,t,strict):
    """Count source-to-target degree lists by allowable prefix sums."""
    @lru_cache(None)
    def extend(i,cur,prev):
        m=n-i
        if m==1: return int(d-cur>=prev-t)
        lower=max(prev-t, ((i+1)*d+strict+n-1)//n-cur)
        upper=(d-cur+t*m*(m-1)//2)//m
        return sum(extend(i+1,cur+e,e) for e in range(lower,upper+1))
    return extend(0,0,-t*n)

@lru_cache(None)
def D(n,t):
    num=comb((t+1)*n,n)-sum((t+1)*e**2*D(e,t) for e in range(1,n) if n%e==0)
    q,r=divmod(num,(t+1)*n*n)
    assert r==0
    return q

@lru_cache(None)
def euler(q,j,t,strict):
    a=[1]+[0]*j
    for i in range(1,j+1):
        r=D(q*i,t)
        c=[(-1)**k*comb(r,k) if strict else comb(r+k-1,k) for k in range(j//i+1)]
        a=[sum(a[m-i*k]*c[k] for k in range(m//i+1)) for m in range(j+1)]
    return -a[-1] if strict else a[-1]

count=0
for t in [2,4,6]:
    for n in range(2,13):
        for d in range(n):
            for strict in [False,True]:
                j=gcd(n,d)
                assert directly(n,d,t,strict)==euler(n//j,j,t,strict), (n,d,t,strict)
                count+=1
print(count,"strict and weak degree-list tests")
print("genus 2 rank 6 strict", [directly(6,d,2,True) for d in range(6)])
print("genus 2 rank 16 degree 4", [directly(16,4,2,s) for s in [True,False]])

def val(x,l):
    if x==0: return float('inf')
    a=0
    while x%l==0: a+=1; x//=l
    return a

def brute(n,q,a,k):
    N=2*n-1; T=N-2; s=k-1; r=T-k
    assert r>=s
    R=range(0,q**a,q)
    v={j:min(a,val(j,q)) for j in R}
    yes=0
    for x in product(R,repeat=T):
        if any(n*v[y]<a for y in x):continue
        if min(v[y] for y in x[:r+1])+min(v[y] for y in x[r:])<a:continue
        yes+=1
    return yes*sum(n*v[x]>=a for x in R)**2

def predicted(n,q,a,k):
    N=2*n-1; T=N-2; s=k-1; r=T-k
    b=(a+n-1)//n; h=(a+1)//2; t=F(1,q)
    return q**(N*a)*t**(2*b)*(t**(T*h)+sum((1-t**j)*sum(t**(j*i+(T-j)*(a-i)) for i in range(b,h)) for j in (r,s)))
count=0
for n,q,maxa in [(3,2,7),(3,3,5),(4,2,4),(4,3,3),(5,2,3)]:
    for k in range(1,n):
        for a in range(1,maxa+1):
            assert brute(n,q,a,k)==predicted(n,q,a,k), (n,q,a,k)
            count+=1
print(count,"counts of points on J (genus two, residues modulo prime powers)")

def series(q,j,t,strict):
    p=[sum(i*D(q*i,t) for i in range(1,k+1) if k%i==0) for k in range(j+1)]
    x=[0]
    for k in range(1,j+1):
        m,r=divmod(p[k]+(-1 if strict else 1)*sum(x[i]*p[k-i] for i in range(1,k)),k)
        assert r==0
        x.append(m)
    return x
count=0
for l in [2,3,5,7,11]:
    for a in [1,2,3,4]:
        for M in [1,2,3,5,7,11]:
            if M%l: 
                q=M*l**a
                for t in [2,4,6,8,10,12]:
                    e=a+val(t*(t+1),l)-val(12,l)
                    mx=2*l**e
                    if q*mx>1500 or mx>140:continue
                    uflag=val(D(q,t),l)==e
                    A=series(q,mx,t,True); W=series(q,mx,t,False)
                    for i in range(1,mx+1):
                        assert min(val(A[i],l),val(W[i],l))>=max(0,e-val(i,l))
                    if not uflag:continue
                    for k in range(1,2*e+4):
                        u=max(0,2*e-k+1)
                        goal=2*l**((u+1)//2) if l==2 else l**(u//2)+l**((u+1)//2)
                        observed=next(i for i in range(1,mx+1) if val(A[i]-W[i],l)<k)
                        assert goal==observed
                        count+=1
print(count,'first-discrepancy checks under the unit condition')
