"""Integer-polynomial certificates for binary octavics. No third-party imports.
Convention f=sum f[i] X^(8-i) Y^i. Transvectants are unnormalized.
Full modular rank certifies full rank in characteristic zero.
"""
from functools import lru_cache
from math import comb, perm, prod
from hashlib import sha256
import json

@lru_cache(None)
def table(m,n,r):
    out=[]
    for i in range(m+1):
        for j in range(n+1):
            s=sum((-1)**k * comb(r,k)*perm(m-i,r-k)*perm(i,k)*perm(n-j,k)*perm(j,r-k) for k in range(r+1))
            if s:
                out.append((i,j,i+j-r,s))
    return out

def tv(f,g,r):
    out=[0]*(len(f)+len(g)-1-2*r)
    for i,j,k,a in table(len(f)-1,len(g)-1,r):
        out[k]+=f[i]*g[j]*a
    return out

def invariants(f):
    g=tv(f,f,4)
    k=tv(f,f,6)
    h=tv(k,k,2)
    m=tv(f,k,4)
    n=tv(f,h,4)
    p=tv(g,k,4)
    q=tv(g,h,4)
    def dot(s,t):return tv(s,t,len(s)-1)[0]
    return {j+2:v for j,v in enumerate([dot(f,f),dot(f,g),dot(k,k),dot(k,m),dot(k,h),dot(m,h),dot(p,h),dot(n,h),dot(q,h)])}

def dims(n):
    # Weight zero minus weight two of Sym^d(Sym^8 C^2).
    a=[[0]*(4*n+1) for i in range(n+1)]
    a[0][0]=1
    for i in range(9):
        for j in range(1,n+1):
            for r in range(i,4*n+1):
                a[j][r]+=a[j-1][r-i]
    return [1]+[a[j][4*j]-a[j][4*j-1] for j in range(1,n+1)]

@lru_cache(None)
def mons(d,a=2):
    if d==0:return ((),)
    return tuple((b,)+v for b in range(a,min(d,10)+1) for v in mons(d-b,b))

def points(n,p):
    # Hashing just supplies fixed small integer test vectors for polynomial evaluation.
    for i in range(n):
        f=[int.from_bytes(sha256(('octic %d %d'%(i,j)).encode()).digest()[:2],'big')%p for j in range(9)]
        yield {a:v%p for a,v in invariants(f).items()}

def profile(O,p):
    basis={}
    ids=[]
    for ix,col in enumerate(O):
        v=list(col)
        for i in range(len(v)):
            if v[i]==0:continue
            if i in basis:
                r=v[i]
                u=basis[i]
                for j in range(i,len(v)):v[j]=(v[j]-r*u[j])%p
            else:
                inv=pow(v[i],-1,p)
                basis[i]=[(a*inv)%p for a in v]
                ids.append(ix)
                break
    return ids

def vector(points,p,m):
    return [prod(a[i] for i in m)%p for a in points]

def ranks(p,lam):
    ds=dims(20)
    pts=list(points(max(ds)+7,p))
    ans={}
    for a in pts:a[10]=(a[10]+lam*a[5]**2)%p
    for d,extra in [(j,()) for j in range(2,11)]+[(16,(5,5,6)),(17,()),(18,(5,5,8)),(20,(6,6,8))]:
        L=mons(d)
        if d>10:
            L=[m for m in L if set(m)&{2,3,4,7,9,10} or m==extra]
        ix=profile((vector(pts,p,m) for m in L),p)
        ans[d]=[len(ix),ds[d]]
    return ans

if __name__=='__main__':
    for p in (1009,10007):
        for lam in (0,1):
            a=ranks(p,lam)
            print('p',p,'lambda',lam, a)
