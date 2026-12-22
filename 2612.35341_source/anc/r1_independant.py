from itertools import combinations
from hashlib import sha256
import sys
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.groebnertools import groebner

q = sp.symbols('q')
K = sp.QQ.frac_field(q)
R, *xs = ring('a,b,c,d,e,f,g,h,i', K, order='lex')
a,b,c,d,e,f,g,h,i = xs
rows = [a*b*c,d*e*f,g*h*i]
cols = [a*d*g,b*e*h,c*f*i]
Q = rows[2]
par = K.gens[0]

def basis(F, extra=()):
    return groebner([F.diff(x) for x in xs] + list(extra), R, method='buchberger')

def word(m):
    return ''.join(str(x)*e for x,e in zip(xs,m))

def s_pairs(G):
    for P,T in combinations(G,2):
        lcm = tuple(map(max,zip(P.LM,T.LM)))
        def multiplier(lm):
            return R.term_new(tuple(x-y for x,y in zip(lcm,lm)),K.one)
        assert (multiplier(P.LM)*P - multiplier(T.LM)*T).rem(G)==0

print('Python',sys.version.split()[0],'SymPy',sp.__version__)
for k in range(4):
    F=sum(rows)+sum(cols[:k]) if k<3 else sum(rows)+cols[0]+cols[1]+par*cols[2]
    G=basis(F, [Q] if k==3 else [])
    assert all(P.LC==1 and max(P.LM)==1 for P in G)
    s_pairs(G)
    print('k',k,'basis',len(G),'pairs',len(G)*(len(G)-1)//2)
    print('added words',' '.join(sorted(word(P.LM) for P in G if sum(P.LM)>2)))
    if k==3:
        for P in G:
            assert len(P)==1 or P in [F.diff(x).monic() for x in xs]
            for c0 in P.values():
                assert set(K.to_sympy(c0).as_powers_dict()) <= {sp.Integer(1),sp.Integer(-1),q}
        J=basis(F)
        assert Q.rem(J)!=0 and all((x*Q).rem(J)==0 for x in xs)
for val in [-1,0,1,-2]:
    F=sum(rows)+cols[0]+cols[1]+val*cols[2]
    G=basis(F)
    result=(Q.rem(G)!=0,sum((x*Q).rem(G)==0 for x in xs))
    assert result==({-1:(True,0),0:(False,9),1:(True,9),-2:(True,9)}[val])
    print('q',val,'Q nonzero and count of mQ zero:',result)
