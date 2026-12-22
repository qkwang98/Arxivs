"""Certificat universel. Les seuls scalaires de réécriture sont ±q^k."""
from collections import Counter, deque
from itertools import combinations

def mon(s): return ''.join(sorted(s))
def divides(a,b): return not (Counter(a)-Counter(b))
def quotient(b,a):
    assert divides(a,b)
    return ''.join(sorted((Counter(b)-Counter(a)).elements()))

def jac_rules(c):
    terms=[('abc',0),('def',0),('ghi',0)]
    terms += [('adg',0),('beh',0),('cfi',1)][:c]
    rules=[]
    for x in 'abcdefghi':
        terms_at_x=sorted((m.replace(x,''),k) for m,k in terms if x in m)
        a,k=terms_at_x[0]
        if len(terms_at_x)==1:
            rules.append((a,None,0))
        else:
            b,l=terms_at_x[1]
            rules.append((a,b,l-k))
    return rules

def step(word,sign,exp,rule):
    a,b,k=rule
    if b is None: return None
    return (mon(quotient(word,a)+b),-sign,exp+k)

def gb(rules):
    def normal(state):
        while state:
            rule=next((r for r in rules if divides(r[0],state[0])),None)
            if rule is None: return state
            next_state=step(*state,rule)
            assert next_state is None or next_state[0]>state[0]
            state=next_state
        return None
    for r,s in combinations(rules,2):
        lcm=mon(''.join((Counter(r[0])|Counter(s[0])).elements()))
        assert normal(step(lcm,1,0,r))==normal(step(lcm,1,0,s)),(lcm,r,s)
    assert all(len(set(a))==len(a) for a,b,k in rules)
    return len(rules)*(len(rules)-1)//2

def in_ideal(start,rules,extra_zero=(),allow_cycle=False):
    # Explore the finite graph of same-degree monomials, tracking scalar changes.
    sym=rules+[(b,a,-k) for a,b,k in rules if b is not None]
    seen={start:(1,0)}
    todo=deque([start])
    while todo:
        word=todo.popleft()
        if any(divides(z,word) for z in extra_zero): return True
        eps,k=seen[word]
        for rule in sym:
            if not divides(rule[0],word): continue
            st=step(word,eps,k,rule)
            if st is None: return True
            z,sign,power=st
            if z not in seen:
                todo.append(z)
                seen[z]=(sign,power)
            elif allow_cycle and seen[z][0]==-sign and abs(seen[z][1]-power)==1:
                return True   # division only by 1+q or 1+1/q
    return False

for c,more in enumerate(('', 'cef bef chi bhi fhi ehi efi efh',
                'cef fgi cdf fhi chi dfi ehi cgi efi dgi efh dfg')):
    rules=jac_rules(c)
    extra=more.split()
    assert all(in_ideal(w,rules) for w in extra)
    pairs=gb(rules+[(w,None,0) for w in extra])
    print(f"c={c}: appartient a J, paires de Buchberger verifiees {pairs}, initial carre-libre")
rules=jac_rules(3)
extra='ghi egh fgi dgh fhi dgi ehi deh dfi def deg efi dfg efh'.split()
ordinary=[w for w in extra if w not in ('def','ghi')]
assert all(in_ideal(w,rules,allow_cycle=True) for w in ordinary)
assert in_ideal('def',rules,extra_zero=('ghi',))
assert all(in_ideal(mon('ghi'+x),rules,extra_zero=ordinary,allow_cycle=True) for x in 'abcdefghi')
pairs=gb(rules+[(w,None,0) for w in extra])
print(f"q non nul, q != -1 : {len(ordinary)} cubiques dans J, 9 produits m*ghi dans J, {pairs} paires pour J+(ghi)")
