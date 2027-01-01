# independent of Lemma 9.1: use ORDINARY powers J^a (own membership criterion) and take N-th finite differences
from math import comb
from check1 import colength, in_Jpower, in_Jbar, M
def fd(vals, N):
    v = list(vals)
    for _ in range(N):
        v = [v[i+1]-v[i] for i in range(len(v)-1)]
    return v
for (n,g,k,amax) in [(3,2,1,13),(3,2,2,13),(4,2,2,14),(4,2,1,14)]:
    m,p=n-1,g-1; T=2*m*p-1; N=T+g; r,s=T-k,k-1
    vals=[colength(n,r,s,g,a,in_Jpower) for a in range(0,amax+1)]
    print((n,g,k),"N-th differences of len(R/J^a):",fd(vals,N),"  formula:",M(n,g,g-1+k))
