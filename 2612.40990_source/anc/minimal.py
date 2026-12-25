"""Two enumerations of minimal octavic hsop lists (BDP Lemma 6.1).
A uses monoid constraints. B uses small sublists and labelled divisor slots.
Both cover unbounded input degrees by proved finite reductions.
"""
from itertools import combinations_with_replacement as multisets, combinations, product
from functools import lru_cache
from math import gcd,lcm,comb
import json
from cuts import compressed,addclosure

DIVS={2:3,3:2,4:1,5:1,7:1}
PAIRS=((2,2),(3,3),(2,4,4),(2,5,5),(3,5,5),(4,4,4),(5,5,5),(2,3,7,7))
BOUNDS={3:[(2,3,6),(2,4,5),(2,4,7)],
        4:[(2,3,4,5,11),(2,3,4,6,11),(2,3,4,7),(2,3,4,8),
           (2,3,4,9),(2,3,5,6),(2,3,6,7,11)]}

@lru_cache(None)
def low(s):
    if any(all(s.count(x)>=f.count(x) for x in f) for f in PAIRS):
        return False
    return all(sum(x in F for x in s)<=k for k,v in BOUNDS.items() for F in v)

def ok(seq):
    return (min(seq)>=2 and low(tuple(sorted(d for d in seq if d<12))) and
            all(sum(d%a==0 for d in seq)>=b for a,b in DIVS.items()))

def blocked_split(seq):
    # Return the first two child lists, or None if no last addition is possible.
    for i,d in enumerate(seq):
        rest=seq[:i]+seq[i+1:]
        for a in range(2,d//2+1):
            u=tuple(sorted((*rest,a)))
            v=tuple(sorted((*rest,d-a)))
            if ok(u) and ok(v):
                return u,v
    return None

def row_data():
    B=compressed()
    L=lcm(*(gcd(*t) for t in B))
    C=12
    R=2*C+L
    assert L==420
    out=[]
    for t,h in B.items():
        g=gcd(*t)
        U=addclosure(t,R)
        # A full block modulo the least generator proves all subsequent hits.
        assert all(x in U for x in range(C,C+min(t)) if x%g==0)
        holes=tuple(x for x in range(2,C) if x%g==0 and x not in U)
        out.append((t,h,g,holes,U))
    return out,R

def reconcile():
    D,_=row_data()
    # For every possible small multiset we compare all rows with gcd 1.
    # For the remaining rows we compute the required numbers of LARGE hits,
    # separately for each gcd. A violated small constraint needs no continuation.
    n=0
    for i in range(7):
        for s in multisets(range(2,12),i):
            n+=1
            # Filling every remaining slot with 420 simultaneously maximizes
            # all counts and adds no small entry.
            ext=ok(s+(420,)*(6-i))
            test=all(sum(x in U for x in s)+6-i>=h for _,h,_,_,U in D)
            assert test==ext, s
            if not ext: continue
            need={a:0 for a in DIVS}
            for t,h,g,holes,U in D:
                if g==1:
                    if sum(x in holes for x in s)>6-h: break
                else:
                    need[g]=max(need[g],h-sum(x in U for x in s))
            else:
                assert low(s), s
                assert all(need[g]==max(0,b-sum(x%g==0 for x in s))
                           for g,b in DIVS.items()), (s,need)
                continue
            assert not low(s),s
    return n

def via_rows():
    D,R=row_data()
    flags=[sum(1<<i for i,(_,_,_,_,U) in enumerate(D) if d in U) for d in range(R)]
    obs={}
    for d in range(2,R):
        bad={flags[d] & ~(flags[a]&flags[d-a]) for a in range(1,d//2+1)}
        if 0 not in bad:
            obs[d]=[m for m in bad if not any(t!=m and (t&m)==t for t in bad)]
    # Count bits in parallel. At each row (a,b,c) records its 1,2,4 bits.
    masks=[sum(1<<i for i,(_,h,_,_,_) in enumerate(D) if h==j) for j in range(1,7)]
    full=(1<<len(D))-1
    def tight(seq):
        a=b=c=0
        for d in seq:
            f=flags[d]
            c^=a&b&f
            b^=a&f
            a^=f
        enough=[a|b|c,b|c,(a&b)|c,c,c&(a|b),b&c]
        t=0
        for mask,e,z in zip(masks,enough,enough[1:]+[a&b&c]):
            if mask & ~e:return -1
            t|=mask & ~z
        return t & full
    valid=0
    ans=[]
    for seq in multisets(obs,6):
        t=tight(seq)
        if t<0:continue
        valid+=1
        if all(all(t&z for z in obs[x]) for x in seq):
            ans.append(seq)
    return dict(candidates=sorted(obs),searched=comb(len(obs)+5,6),valid=valid,minimal=ans)

@lru_cache(None)
def large_atoms(s,L):
    m=L*((11+L)//L)
    # Every multiple of L at least 2*m splits as m+(d-m).
    good={d for d in range(L,2*m,L) if d>=2 and (d>=12 or low(s+(d,)))}
    return tuple(d for d in sorted(good) if d>=12 and not any(d-a in good for a in good))

def via_slots():
    candidates=set()
    parts=0
    slots=0
    for i in range(7):
        for s in multisets(range(2,12),i):
            if not low(s): continue
            parts+=1
            q=6-i
            patterns={(1,)*q}
            for g,b in DIVS.items():
                r=max(0,b-sum(d%g==0 for d in s))
                patterns={tuple(sorted(lcm(x,g) if j in J else x for j,x in enumerate(u)))
                          for u in patterns for J in combinations(range(q),r)}
            for u in patterns:
                slots+=1
                for more in product(*(large_atoms(s,L) for L in u)):
                    seq=(*s,*sorted(more))
                    assert ok(seq)
                    candidates.add(seq)
    return dict(parts=parts,slots=slots,checked=len(candidates),
                minimal=sorted(s for s in candidates if blocked_split(s) is None))

OLD=((2,3,4,5,6,7),(2,3,4,5,8,42),(2,3,4,5,9,42),(2,3,4,5,10,42),
     (2,3,4,6,8,35),(2,3,4,6,9,35),(2,3,4,7,8,30),(2,3,4,7,9,30),
     (2,3,4,8,9,210),(2,3,5,6,9,28),(2,3,5,6,10,28),(2,3,5,9,12,14),(2,4,5,6,8,21))

def verify():
    parts=reconcile()
    b=via_slots()
    a=via_rows()
    assert a['minimal']==b['minimal'] and len(a['minimal'])==11
    assert all(ok(s) for s in OLD)
    old=[dict(sequence=s,children=blocked_split(s)) for s in OLD]
    assert all((v['children'] is None)==(v['sequence'] in a['minimal']) for v in old)
    return dict(small_parts=parts,by_rows=a,by_slots=b,old=old)

if __name__=='__main__':
    print(json.dumps(verify()))
