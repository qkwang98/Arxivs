"""Independent integer check of Supplement 2, pp. 22–26.
No dependency on the distributed script, log, certificates, or third-party packages.
"""
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
from math import comb
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O so validation checks remain active.")

E = tuple(combinations(range(4),2))
P = tuple(range(4))
A = tuple(product(range(6),repeat=5))
I = tuple(tuple(int(i==j) for j in range(5)) for i in range(5)) + ((-1,)*5,)
R = tuple(tuple(sum(I[i][j] for i,e in enumerate(E) if p in e) for j in range(5)) for p in P)
crossings = [(R[p],I[i]) for p in P for i,e in enumerate(E) if p in e]
crossings += [(I[i],I[j]) for i,j in combinations(range(6),2) if not set(E[i]) & set(E[j])]
assert len(crossings)==15 and all(any(abs(u[i]*v[j]-u[j]*v[i])==1
    for i,j in combinations(range(5), 2)) for (u,v) in crossings)
print("Inertia pairs with a unit 2x2 minor:",len(crossings))

def divisor(t,theta,a):
    # Return d and m_i of dL - sum m_i E_i, using floors at all exceptional divisors.
    b = a + (-sum(a),)
    k = 3*t+theta
    d = (k+b[5]) // 6
    m = tuple((d if p in E[5] else 0) - ((k if p in E[5] else 0)-t +
            sum(x for e,x in zip(E,b) if p in e))//6 for p in P)
    return (d,)+m

def rational_rank(rows):
    # Fraction-free matrix elimination. The row operations preserve the Q-span.
    piv = {}
    for u in rows:
        for i in range(len(u)):
            x = u[i]
            if x:
                if i not in piv:
                    piv[i] = u
                    break
                v = piv[i]
                u = [v[i]*a-x*b for a,b in zip(u,v)]
    return len(piv)

@lru_cache(None)
def h0(D):
    d,m0,m1,m2,m3 = D
    if d < 0: return 0
    mono = [(i,j) for i in range(d+1) for j in range(d-i+1)
            if d-i>=m0 and d-j>=m1 and i+j>=m2]
    # Taylor coefficients at (1,1) differ from derivative rows only by p!q!.
    rows = ([comb(i,p)*comb(j,q) for i,j in mono] for p in range(m3) for q in range(m3-p))
    return len(mono)-rational_rank(rows)

@lru_cache(None)
def hh(D):
    d,*m = D
    a = h0(D)
    b = h0((-3-d,)+tuple(-1-x for x in m))
    chi = (d+1)*(d+2)//2 - sum(x*(x+1)//2 for x in m)
    c = a+b-chi
    assert c >= 0
    return (a,c,b)

def chi(theta,t):
    # Derive from J² = 6³, JE = 0, E² = -4·6³, H = 3J - E, K = 4H.
    J2 = 6**3
    E2 = -4*J2
    H2 = (3**2)*J2 + E2
    K2 = 16*H2
    sig = (6**2-10)*J2//3
    chiO = (K2-sig)//8
    return chiO + ((3*t+theta)*(3*t+theta-12)*J2+t*(t-4)*E2)//2

T = {0:[(0,0,4626),(1,50,1975),(22,370,654),(158,550,158),(654,370,22),
       (1975,50,1),(4626,0,0),(8406,0,0)],
     1:[(0,15,2805),(6,288,1020),(72,585,279),(372,546,48),(1275,216,3),
       (3330,0,0),(6678,0,0),(11106,0,0)]}
totals = {}
active = {}
for theta in (0,1):
    for t in range(-1,10):
        sp = {}
        res = [0,0,0]
        for a in A:
            D = divisor(t,theta,a)
            h = hh(D)
            if h[1]:
                assert h == (0,1,0), (theta,t,a,h)
                sp[a] = D
            for i,u in enumerate(h):
                res[i] += u
        target = 1926+540*t*(t-4) if not theta else 738+540*t*t-1512*t
        assert res[0]-res[1]+res[2] == target == chi(theta,t)
        if t <= 6: assert tuple(res)==T[theta][t+1]
        else: assert res[1:]==[0,0]
        totals[theta,t] = tuple(res)
        active[theta,t] = sp
        print("theta=%d, t=%2d, h^0,h^1,h^2=%s, active chars=%d" % (theta,t,res,len(sp)))
for t in range(-1,6): assert totals[0,t]==totals[0,4-t][::-1]
assert [sum(len(ds) for (th,t),ds in active.items() if th==theta) for theta in (0,1)]==[1390,1650]
print("Both RR polynomials agree. On every nonzero H^1 eigenspace: (h0,h1,h2)=(0,1,0).")
H=[totals[0,t][0] for t in range(10)]
num=[sum((-1)**i*comb(3,i)*H[t-i] for i in range(0,min(t,3)+1)) for t in range(10)]
assert num==[1,19,95,245,465,505,-201,-49,0,0] and sum(num)==1080
print("R Hilbert numerator, degrees 0-9:",num,"sum",sum(num))

C = {c for c in A if divisor(1,0,c)==(0,)*5}
monos = {tuple(b.count(i) for i in range(5)) for b in combinations_with_replacement(range(6),3)
         if set().union(*(E[i] for i in b))==set(P)}
assert C==monos and len(C)==22
print("Section characters =",len(C),"= all degree-3 monomials covering the four vertices.")
def add(a,c): return tuple((i+j)%6 for i,j in zip(a,c))
def plus(a,c): return tuple(i+j for i,j in zip(a,c))
lines = tuple((1,)+tuple(int(p in e) for p in P) for e in E)
exceptionals = tuple((0,)+tuple(-int(p==q) for p in P) for q in P)
classes = lines + exceptionals

@lru_cache(None)
def path(D,Z):
    if not any(Z): return True
    for i,x in enumerate(Z):
        if not x: continue
        new = plus(D,classes[i])
        if hh(new)!=(0,1,0): continue
        if path(new,Z[:i]+(x-1,)+Z[i+1:]): return True
    return False

def verify_path(a,c,D,U):
    # In the divisor class group, solve for residual E_p after subtracting the six line terms.
    n = tuple((i+j)//6 for i,j in zip(a,c))
    n += (U[0]-D[0]-sum(n),)
    diff = tuple(D[p+1] - U[p+1] +sum(x for x,e in zip(n,E) if p in e) for p in P)
    Z = n+diff
    assert min(Z)>=0
    assert tuple(sum(x*cl[i] for x,cl in zip(Z,classes)) + D[i] for i in range(5))==U
    assert path(D,Z)

for theta in (0,1):
    counts = []
    for t in range(-1,5):
        count=0
        src = active[theta,t]
        tgt = active[theta,t+1]
        for a,D in src.items():
            for c in C:
                b = add(a,c)
                if b not in tgt: continue
                count+=1
                verify_path(a,c,D,tgt[b])
        counts.append(count)
    if theta == 1: assert counts==[240,3546,5604,2748,0,0]
    print("Nonzero multiplication entries, verified paths theta=%d, t=-1,...,4:"%theta,counts)
a=(0,0,2,0,5)
c=(0,0,2,1,0)
assert c in C and active[0,0][a]==active[0,1][add(a,c)]==(-2,0,0,0,-2)
assert max(plus(a,c))<6
print("Remark 3.4 eigencharacter example confirmed.")
h=sum(totals[0,t][1] for t in range(5))
q=totals[0,0][1]
c=(1872-1080)//8
delta=Fraction(c,h-c)
assert (h,q,c,delta)==(1390,50,99,Fraction(99,1291))
a1=totals[0,4][1]+totals[0,3][1]-3*totals[0,4][1]
gap=Fraction(a1-228,5)-Fraction(a1,1079)
assert a1==270 and gap==Fraction(43968,5395)>8
print("h, q, c, delta, a1 min, final bound =",h,q,c,delta,a1,gap)
print("All integer checks passed.")
