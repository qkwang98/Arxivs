"""Check all inequalities and minimality from a single free slot, no author imports."""
from itertools import combinations, combinations_with_replacement as multisets
from functools import cache
from math import gcd,lcm,comb
from pathlib import Path
import json
base=Path(__file__).resolve().parents[1]
A=tuple(range(2,11))
D={2:3,3:2,4:1,5:1,7:1}
gaps={0:[''],1:['2','3'],2:['35','25','24','23'],3:['247','245','237','236','235','234'],
      4:['2367*','2356','2349','2348','2347','2346*','2345*']}
def dig(s): return tuple(11 if i=='*' else int(i) for i in s)
expected={(1,dig(s)):6-j for j,S in gaps.items() for s in S}
expected.update({(k,()):v for k,v in D.items()})
expected.update({(2,(2,)):2,(2,(2,4)):1,(3,(3,)):1})
H={}
for k in range(10):
    for U in combinations(A,k):
        if any(x+y<=10 and x+y not in U for x in U for y in U): continue
        h=max([0]+[b-sum(i%d==0 and i not in U for i in A) for d,b in {1:6,**D}.items()])
        H[U]=h
assert len(H)==79
found={}
for U,h in H.items():
    if h==0 or any(a==h and set(T)<set(U) for T,a in H.items()): continue
    # Compute smallest elements in each reachable residue class by relaxation.
    g=gcd(*U)
    m=min(U)
    r={0:0}
    for _ in range(m):
        for u in U:
            for j,x in list(r.items()):
                z=(j+u)%m
                r[z]=min(x+u,r.get(z,10**6))
    assert len(r)==m//g
    holes=tuple(j for j in range(2,max(r.values())+1) if j%g==0 and j<r[j%m])
    found[g,holes]=h
assert found==expected
print('All 28 inequalities and their infinite tails check out.')
@cache
def allowed(s):
    if any(all(s.count(j)>=w.count(j) for j in set(w)) for w in forbidden):return False
    return all(sum(x in w for x in s)<=b for b,w in caps)
forbidden=list(map(dig,['22','33','244','255','355','444','555','2377']))
caps=[(3,dig(w)) for w in ['236','245','247']]+[(4,dig(w)) for w in gaps[4]]
def needs(s):
    return {g:max(0,b-sum(x%g==0 for x in s)) for g,b in D.items()}
count=0
for i in range(7):
    for s in multisets(range(2,12),i):
        n={d:0 for d in [1,*D]}
        for (g,F),h in found.items():
            n[g]=max(n[g],h-sum(x%g==0 and x not in F for x in s))
        cap=n.pop(1)<=6-i
        ok=cap and max(n.values())<=6-i
        needs_s=needs(s)
        assert ok==(allowed(s) and max(needs_s.values())<=6-i)
        if ok: assert n==needs_s
        count+=1
print('Small patterns checked:',count)

# Any 5 fixed coordinates satisfying short constraints and short by at most
# one per divisor have completion set M(s,v) = allowed small multiples of v
# and all multiples of v >=12. For d>=2*w split off w, w=v*ceil(12/v).
# For v>=12 the only possible d is v. For v<12 include all multiples below 2*w except 25, which always splits as 10+15 (v=5, no low constraint on 10).
pool=set(range(2,12))|{d for v in range(1,421) if 420%v==0 for d in range(v,2*v*((11+v)//v),v) if d>=12}
assert len(pool)==34 and [v for v in range(1,421) if 420%v==0 and 25%v==0 and 25<2*v*((11+v)//v)]==[5]
A0=tuple(sorted(pool-{25}))
assert A0==tuple(range(2,24))+tuple(d for d in range(24,421) if 420%d==0)
# Recover paper's 31 possible coordinates from necessary conditions:
# if d splits into a,b preserving all memberships, no minimum uses d.
def flags(d):
    return {row for row in found if d>=2 and d%row[0]==0 and d not in row[1]}
F={d:flags(d) for d in range(1,444)}
A1=tuple(d for d in range(2,444) if all(F[d]-(F[a]&F[d-a]) for a in range(1,d//2+1)))
assert set(A1)<=set(A0)
print('Using',len(A0),'possible coordinates, filtered membership count',len(A1))
@cache
def completions(s,v):
    w=((11+v)//v)*v
    M={d for d in range(v,2*w,v) if d>=2 and (d>=12 or allowed(tuple(sorted(s+(d,)))))}
    return M-{a+b for a in M for b in M}
@cache
def short(s):
    return tuple(x for x in s if x<12)
def atoms(rest):
    s=short(rest)
    if not allowed(s):return ()
    v=1
    for g,b in D.items():
        n=sum(d%g==0 for d in rest)
        if n<b-1:return ()
        if n<b:v=lcm(v,g)
    return completions(s,v)
# A minimal list must have ALL its entries atoms of their completion sets.
ans=[]
valid=0
seen=0
for r in multisets(A0,5):
    seen+=1
    T=atoms(r)
    if not T:continue
    if all(d in A1 for d in r):
        v=lcm(*(g for g,k in needs(r).items() if k))
        valid+=sum(d>=r[-1] and d%v==0 and (d>=12 or allowed(short(r)+(d,))) for d in A1)
    for d in T:
        if d<r[-1]:continue
        seq=r+(d,)
        if all(x in atoms(seq[:i]+seq[i+1:]) for i,x in enumerate(r)):
            ans.append(seq)
assert seen==435897 and len(ans)==11
print('Five-entry multisets:',seen,'feasible within 31:',valid,'minimal:',len(ans))
print(ans)
data=json.loads((base/'minimal.json').read_text())
assert list(A1)==data['by_rows']['candidates']
assert valid==data['by_rows']['valid']
assert list(map(list,ans))==data['by_rows']['minimal']==data['by_slots']['minimal']


# Verify divisor assignments with labelled positions throughout.
from itertools import product
@cache
def labelled(n,r):
    choices=[tuple(combinations(range(n),k)) for k in r]
    patterns=set()
    for A in product(*choices):
        v=[1]*n
        for g,J in zip(D,A):
            for j in J:
                v[j]=lcm(v[j],g)
        patterns.add(tuple(sorted(v)))
    return patterns

cand=set()
parts=slots=0
for k in range(7):
    for s in multisets(range(2,12),k):
        if not allowed(s):continue
        parts+=1
        for V in labelled(6-k,tuple(needs(s).values())):
            slots+=1
            for R in product(*[tuple(d for d in completions(s,v) if d>=12) for v in V]):
                cand.add(s+tuple(sorted(R)))
print('Labelled search with final deduplication:',parts,slots,len(cand))
assert (parts,slots,len(cand))==(4075,6200,840)
assert set(ans)<=cand
assert all(allowed(short(t)) and not any(needs(t).values()) for t in cand)
