#!/usr/bin/env python3
"""Standalone exact verifier. Requires only Python 3's standard library.

Checks seven collision differentials and the complete negative tangent and
linear syzygy presentation at the actual twenty-point source. The two primes
are 32003 and 65521. A modular nonzero minor is a characteristic-zero rank
certificate because all evaluation pivots used below are invertible modulo p.
The point coordinates are integers; no floating-point arithmetic is used.
"""
import itertools,json,random,time

P20=[[16,44,20,16],[31,51,-51,-52],[32,22,62,58],[-52,-75,15,-22],
 [-63,-76,38,78],[63,-89,53,2],[16,68,90,58],[67,-59,60,-96],
 [36,-83,-84,-90],[-51,-38,54,-92],[19,-16,13,52],[-49,33,-40,64],
 [-24,28,-98,70],[-78,18,68,-28],[5,42,-78,82],[-34,-19,95,-41],
 [32,-26,-92,-82],[45,97,-72,3],[-72,-25,-1,-82],[-95,76,-99,-45]]

def points(n):
    if n==20:return P20
    rng=random.Random(20261130+n)
    return [[rng.randrange(-99,100) for _ in range(4)] for _ in range(n)]

def monomials(k):
    return [tuple(c.count(i) for i in range(4))
            for c in itertools.combinations_with_replacement(range(4),k)]

def rref(A,p):
    if not A:return [],[],[]
    A=[[x%p for x in row] for row in A]
    nr,nc=len(A),len(A[0]);r=0;piv=[];ids=list(range(nr));chosen=[]
    for c in range(nc):
        k=next((k for k in range(r,nr) if A[k][c]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];ids[r],ids[k]=ids[k],ids[r]
        a=pow(A[r][c],-1,p);A[r]=[(x*a)%p for x in A[r]]
        for i in range(nr):
            if i!=r and A[i][c]:
                b=A[i][c];A[i]=[(x-b*y)%p for x,y in zip(A[i],A[r])]
        piv.append(c);chosen.append(ids[r]);r+=1
        if r==nr:break
    return A[:r],piv,chosen

def rank(A,p):return len(rref(A,p)[1])
def transpose(A):return [list(x) for x in zip(*A)]

def kernel(A,p):
    R,piv,_=rref(A,p);nc=len(A[0]);free=[j for j in range(nc) if j not in piv]
    K=[[0]*len(free) for _ in range(nc)]
    for a,j in enumerate(free):
        K[j][a]=1
        for i,c in enumerate(piv):K[c][a]=-R[i][j]%p
    return K

def inverse(A,p):
    n=len(A)
    R,piv,_=rref([row+[int(i==j) for j in range(n)] for i,row in enumerate(A)],p)
    assert piv[:n]==list(range(n))
    return [row[n:] for row in R]

def mv(A,v,p):return [sum(x*y for x,y in zip(row,v))%p for row in A]
def value(point,e,p):
    z=1
    for x,a in zip(point,e):z=z*pow(x,a,p)%p
    return z

def collision(n,p):
    pts=points(n);mon=sum([monomials(k) for k in range(4)],[])
    E=[[value(pt,e,p) for e in mon] for pt in pts]
    _,piv,_=rref(E,p)
    assert len(piv)==n and piv[:15]==list(range(15))
    basis=[mon[j] for j in piv];Einv=inverse([[row[j] for j in piv] for row in E],p)
    top=[k for k,e in enumerate(basis) if sum(e)==3]
    missing=[j for j in range(15,35) if j not in piv]
    J=[];W=[];cubics=monomials(3);ix3={e:i for i,e in enumerate(cubics)}
    for m in missing:
        co=mv(Einv,[row[m] for row in E],p)
        w=[0]*20;w[ix3[mon[m]]]=1
        for k in top:w[ix3[basis[k]]]=(w[ix3[basis[k]]]-co[k])%p
        W.append(w)
        grad=[]
        for pt in pts:
            for v in range(4):
                def diff(e):
                    if not e[v]:return 0
                    ee=list(e);ee[v]-=1
                    return e[v]*value(pt,ee,p)%p
                grad.append((diff(mon[m])-sum(c*diff(e) for c,e in zip(co,basis)))%p)
        for k in top:
            J.append([-Einv[k][i]*grad[4*i+j]%p for i in range(n) for j in range(4)])
    rk=rank(J,p);assert rk==4*n-5
    for row in J:
        assert all(sum(row[4*i+j] for i in range(n))%p==0 for j in range(4))
        assert sum(row[4*i+j]*pts[i][j] for i in range(n) for j in range(4))%p==0
    return {'n':n,'prime':p,'rank':rk,'kernel':5,'profile':[1,4,10,n-15]},W

def twenty_tangent(W,p):
    mon={k:monomials(k) for k in range(6)}
    ix={k:{m:i for i,m in enumerate(mm)} for k,mm in mon.items()}
    q=len(W)
    def generator_products(k):
        M=[[0]*(q*len(mon[k])) for _ in mon[3+k]]
        for a,w in enumerate(W):
            for j,b in enumerate(mon[k]):
                for i,c in enumerate(mon[3]):
                    M[ix[3+k][tuple(x+y for x,y in zip(b,c))]][a*len(mon[k])+j]=w[i]
        return M
    M4=generator_products(1);assert rank(M4,p)==35
    L=kernel(M4,p);ell=len(L[0]);assert ell==25
    M5=generator_products(2);assert rank(M5,p)==56
    Q=[[0]*(4*ell) for _ in range(q*10)]
    for a in range(q):
        for v,b in enumerate(mon[1]):
            for w,c in enumerate(mon[1]):
                row=a*10+ix[2][tuple(x+y for x,y in zip(b,c))]
                for s in range(ell):Q[row][4*s+w]=(Q[row][4*s+w]+L[4*a+v][s])%p
    assert rank(Q,p)==94
    WR,wp,_=rref(W,p);free=[j for j in range(20) if j not in wp]
    Red=[[0]*20 for _ in free]
    for z,j in enumerate(free):
        Red[z][j]=1
        for i,c in enumerate(wp):Red[z][c]=-WR[i][j]%p
    result={}
    for drop in (1,2,3):
        sd=3-drop;td=4-drop;da=len(mon[sd]);db=5 if td==3 else len(mon[td])
        H=[[0]*(q*da) for _ in range(ell*db)]
        for s in range(ell):
            for a in range(q):
                for v,c in enumerate(mon[1]):
                    l=L[4*a+v][s]
                    if not l:continue
                    for j,b in enumerate(mon[sd]):
                        k=ix[td][tuple(x+y for x,y in zip(b,c))]
                        if td==3:
                            for z in range(5):H[5*s+z][a*da+j]=(H[5*s+z][a*da+j]+l*Red[z][k])%p
                        else:H[db*s+k][a*da+j]=(H[db*s+k][a*da+j]+l)%p
        rk=rank(H,p);result[str(-drop)]={'shape':[len(H),len(H[0])],'rank':rk,'kernel':len(H[0])-rk}
    assert [result[str(-d)]['kernel'] for d in (1,2,3)]==[25,0,0]
    return {'prime':p,'cubic_generators':15,'linear_syzygies':25,
            'degree5_syzygies':94,'linear_syzygy_products_rank':94,
            'negative_tangent':result,'lower_weights':'zero: ideal generated in degree3'}

if __name__=='__main__':
    start=time.monotonic();report={'collision':[],'twenty_tangent':[]}
    for p in (32003,65521):
        for n in range(20,27):
            row,W=collision(n,p);report['collision'].append(row)
            if n==20:report['twenty_tangent'].append(twenty_tangent(W,p))
    report['elapsed_seconds']=round(time.monotonic()-start,3)
    report['status']='all exact checks passed'
    print(json.dumps(report,indent=2))
