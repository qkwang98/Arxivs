"""Second check of the octavic sections. Independent arithmetic, no author modules.
Use integer labelled evaluations. Rational relation data can be verified without
rational reconstruction, see check(). The input is relations.json.
"""
from math import comb,prod,gcd,lcm
from itertools import combinations
from functools import cache
from fractions import Fraction
from pathlib import Path
import json

def diff(a,dx,dy):
    for _ in range(dx):
        a=[(len(a)-1-i)*v for i,v in enumerate(a[:-1])]
    for _ in range(dy):
        a=[i*v for i,v in enumerate(a) if i]
    return a

def bracket(a,b,s):
    o=[0]*(len(a)+len(b)-2*s-1)
    for j in range(s+1):
        r=(-1)**j*comb(s,j)
        u=diff(a,s-j,j)
        v=diff(b,j,s-j)
        for i,x in enumerate(u):
            for k,y in enumerate(v):
                o[i+k]+=r*x*y
    return o

def values(f):
    k=bracket(f,f,6)
    g=bracket(f,f,4)
    h=bracket(k,k,2)
    m=bracket(f,k,4)
    def join(a,b):
        assert len(a)==len(b)
        return bracket(a,b,len(a)-1)[0]
    return [0,0,join(f,f),join(g,f),join(k,k),join(m,k),join(h,k),
            join(h,m),join(h,bracket(k,g,4)),join(h,bracket(h,f,4)),join(h,bracket(h,g,4))]

def sample():
    # A fixed array of small coefficients, chosen separately from octic.py.
    t=71
    pts=[]
    for _ in range(119):
        f=[]
        for i in range(9):
            t=t*48271%2147483647
            f.append((t%9-4)*comb(8,i))
        pts.append(values(f))
    scale=[gcd(*(x[i] for x in pts)) for i in range(11)]
    scale[:2]=[1,1]
    return scale, [[v//w for v,w in zip(pt,scale)]for pt in pts]

def words(w,letters='456789A'):
    if not w:
        yield ''
    for i,a in enumerate(letters):
        x=int(a,16)
        if x<=w:
            for t in words(w-x,letters[i:]):yield a+t

def ev(x,w):
    return prod(x[int(i,16)] for i in w)

def mat(pts,w):
    M=list(words(w,'23456789A'))
    return M,[[ev(x,t) for t in M]for x in pts]

@cache
def box(m,n,k):
    # coefficients of the Gaussian binomial for an m x n rectangle
    if k==0:return 1
    if not m*n or k<0 or k>m*n:return 0
    return box(m,n-1,k)+box(m-1,n,k-n)

def dim(w):
    return box(w,8,4*w)-box(w,8,4*w-1)

def rank(A,p):
    a=[list(x%p for x in row)for row in A]
    r=0
    for j in range(len(a[0])):
        h=next((k for k in range(r,len(a)) if a[k][j]),None)
        if h is None:continue
        a[r],a[h]=a[h],a[r]
        pivot=a[r]
        inv=pow(pivot[j],-1,p)
        for i in range(r+1,len(a)):
            c=a[i][j]*inv%p
            if c:
                for z in range(j,len(pivot)):
                    a[i][z]=(a[i][z]-c*pivot[z])%p
        r+=1
    return r

def check():
    raw=json.loads(Path(__file__).with_name('relations.json').read_text())
    scale,pts=sample()
    assert scale==raw['scale'] and scale[10]==2*scale[5]**2
    p=100003
    assert all(p%k for k in range(2,317))
    records={}
    polys={}
    for w in [*range(2,11),*range(16,21)]:
        M,A=mat(pts,w)
        r=rank(A,p)
        assert r==dim(w),(w,r,dim(w))
        records[w]={'columns':len(M),'rank':r}
        if w<16: continue
        rel=raw['relations'][str(w)]
        assert rel and set(rel)<=set(M) and all(isinstance(v,int) and v for v in rel.values())
        c=[rel.get(y,0) for y in M]
        # EXACT integer zero, with no modular reduction
        assert all(sum(x*y for x,y in zip(row,c))==0 for row in A)
        polys[w]={x:v for x,v in rel.items() if x[0] not in '23'}
    # Verify the tabulated normalized coefficients without relying on the
    # primitive scaling of each chosen relation.
    pairs={
        16: {'4444':-972,'448':-4212,'457':357210,'466':1232,'556':-238140,'6A':2016,'79':-119070,'88':729},
        17: {'449':72,'467':-204,'566':112,'7A':-162,'89':324},
        18: {'4446':116640,'44A':157464,'459':-25719120,'468':-305208,'567':17146080,'666':-98000,'8A':-26244,'99':8573040},
        19: {'4447':-1458,'4456':1944,'469':1584,'478':-4860,'559':-306180,'568':-324,'577':306180,'667':-1750,'9A':2592},
        20: {'44444':-551124,'4448':-2480058,'4457':198404640,'4466':714564,'4556':-131351220,'46A':1284984,'479':-64297800,'55A':-12400290,'569':-4286520,'578':24800580,'668':-141750,'AA':104976}}
    assert polys==pairs
    # Two octavics supported on consecutive translates of {0,5}
    bad=[]
    for i in [0,1]:
        v=values([int(j in (i,i+5)) for j in range(9)])
        assert v[5] and all(v[t]==0 for t in [2,3,4,7,9])
        bad.append(-Fraction(v[10],v[5]**2))
    assert bad==[0,-Fraction(945,4)]
    R=polys
    assert -Fraction(R[20]['55A'],R[20]['AA'])==Fraction(945,8)
    assert Fraction(R[19]['4447'],R[19]['478'])==Fraction(3,10)
    assert Fraction(R[20]['44444'],R[20]['4448'])==Fraction(2,9)
    assert -Fraction(R[16]['556'],R[16]['6A'])==Fraction(945,8)
    assert Fraction(R[17]['566']*R[18]['567'],R[17]['7A']*R[18]['666'])==Fraction(3024,25)
    # Compute admissible truncated sets using pairwise addition only.
    A=set('23456789A')
    cuts={}
    for mask in range(512):
        U={j for j in range(2,11) if mask>>(j-2)&1}
        if any(x+y<=10 and x+y not in U for x in U for y in U): continue
        k=''.join(format(j,'X') for j in sorted(U))
        h=max([0]+[b-len({j for j in range(2,11) if j%e==0}-U)
             for e,b in [(1,6),(2,3),(3,2),(4,1),(5,1),(7,1)]])
        cuts[k]=len(U)-h
    minima={s:q for s,q in cuts.items() if q and not any(v>=q and set(t)<set(s)for t,v in cuts.items())}
    assert len(cuts)==79 and len(minima)==23
    # On each *exact* support, a relation with exactly one remaining
    # monomial is impossible. Discard these cases first.
    possible=set()
    checks=0
    for S,q in minima.items():
        assert set(S)<=A-{'2','3'} and len(S)-q in (0,1)
        for k in range(1,len(S)+1):
            for T in combinations(S,k):
                checks+=1
                if any(sum(set(x)<=set(T) for x in rel)==1 for rel in R.values()):continue
                assert len(S)-q==1
                possible.add(''.join(T))
    assert possible=={'7','48','478','5','5A','69','48A','567A','68A'}
    return dict(ranks=records,special_parameters=list(map(str,bad)),
        minima=minima,support_checks=checks,survivors=sorted(possible))

if __name__=='__main__':
    print(json.dumps(check(),indent=1))
