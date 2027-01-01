"""Restricted determinant cubic on the genus-two curve by principal parts.

Uses only SymPy and exact arithmetic. The free differential is (z+w*x)dx/y.
The Cech transition has (1,2)-entry beta from the disc to its complement.
The residue pairing gives beta(F)=1. The interpolation convention in the
earlier jets_v4 calculation has parameters -1/8 times those used here.
"""
import sympy as S

if not __debug__:
    raise SystemExit("Keep assertions enabled.")
x,y,u,v,z,w,t,xi = S.symbols('x y u v z w t xi')
F = x*(x-1)
f = 1+F*(x-2)*(x-3)*(x-4)
G,H = F*(4*x-11), y-1
a = u*G+v*H
eta = S.Rational(3,8)*(y+1)/((x-3)*(x-2))
r = z+w*x-u*eta

def red(expression):
    """Reduce the numerator modulo y²=f(x). All denominators depend on x alone."""
    num, den = S.fraction(S.together(expression))
    assert y not in den.free_symbols
    return S.cancel(S.rem(num, y*y-f, y)/den)

def at(form, j):
    return form.subs({x:j,y:1})

assert [sum(at(form,j) for j in (2,3))/8 for form in (F,G,H)] == [1,0,0]
assert red(H*eta-S.Rational(3,8)*F*(x-4)) == 0
lift = 0
for j in (2,3):
    # Taylor expansion on the positive sheet at p_j. Its negative gives the
    # expansion at the conjugate point, where the basis must have no pole.
    g = S.sqrt(f.subs(x,t+j)).series(t,0,3).removeO()
    sub = {x:t+j,y:g}
    at_zero = S.cancel(t*eta.subs(sub)).subs(t,0)
    assert at_zero == at(G,j)/8
    # Multiply by t^3 before expanding, and retain only coefficients 0,1,2.
    tr = S.cancel(t*r.subs(sub))
    target = S.cancel(tr**3/a.subs(sub)).series(t,0,3).removeO().expand()
    for k in (3,2,1):
        coeff = S.cancel(target.coeff(t,3-k)/2)
        assert {sum(m) for m in S.Poly(coeff,u,v,z,w,domain=S.QQ).monoms()} == {2}
        Y = sum(g.coeff(t,i)*(x-j)**i for i in range(k))
        L = (y+Y)/(x-j)**k
        if k==1:
            L -= (y+1)*((1-j)/x+j/(x-1))
        if k==2:
            L -= (y+1)*(-1/x+1/(x-1))
        assert S.cancel(L.subs({x:t+j,y:-g})).as_numer_denom()[1].subs(t,0) != 0
        assert S.degree(S.cancel(L).as_numer_denom()[1],x)*2 >= max(
            2*i+5*h for i,h in S.Poly(S.cancel(L).as_numer_denom()[0],x,y).monoms())
        lift += coeff*L
        target = S.expand(target-2*coeff*g*t**(3-k))
    assert all(S.cancel(target.coeff(t,k)) == 0 for k in range(3))

P = red(r**3-a*lift)
p = S.Poly(P,x,y)
assert set(p.monoms()) <= {(0,0),(1,0),(2,0),(3,0),(0,1)}
d = p.coeff_monomial(x**3)/4
e = p.coeff_monomial(y)
c = p.coeff_monomial(x**2)+15*d
b = p.coeff_monomial(x)+c-11*d
a0 = p.coeff_monomial(1)+e
basis = (1,x,F,G,H)
terms = tuple(map(S.expand,(a0,b,c,d,e)))
assert S.expand(P-sum(A*B for A,B in zip(terms,basis))) == 0
print("Normalisation beta(F)=1. Coordinates in the basis (1,x,F,G,H).")
for name,term in zip(("1","x","F","G","H"),terms):
    assert {sum(m) for m in S.Poly(term,u,v,z,w,domain=S.QQ).monoms()} == {3}
    print(name, term)
assert terms[3]==w**3/4
assert P.subs({u:0,v:0}).expand()==((z+w*x)**3).expand()
expected = (z+w*x-S.Rational(3,8)*xi*F*(x-4))**3
assert red(P.subs({u:xi*H,v:-xi*G})-expected)==0
print("Principal parts, regularity, homogeneous cubic and incidence identity verified.")
# Convert to the earlier q0 convention and the representative with no
# v-dependent terms in the H component. This does not use the old script.
A0,A1,A2,A3,A4 = [S.expand(h.subs({u:-8*u,v:-8*v})) for h in terms]
correction = S.cancel((A4-A4.subs(v,0))/v)
adjusted = (A0,A1,A2,S.expand(A3-u*correction),S.expand(A4-v*correction))
print("After the -8 substitution and a change of representative.")
for name,term in zip(("1","x","F","G","H"),adjusted):
    print(name,term)
# A direct rank certificate from the actual cubic modulo ambiguity.
# Reduction is used only for a lower bound on rank over the rationals.
from itertools import combinations_with_replacement
prime = 32003
assert S.isprime(prime)

def exponents(d):
    for m in combinations_with_replacement(range(4),d):
        yield tuple(m.count(i) for i in range(4))

def coefficient(q):
    num,den = map(int,q.as_numer_denom())
    return num*pow(den,-1,prime)%prime

pivots = {}
for eq in (*terms[:3],v*terms[3]-u*terms[4]):
    poly = S.Poly(eq,u,v,z,w,domain=S.QQ)
    entries = [(m,coefficient(val)) for m,val in poly.terms()]
    for mon in exponents(10-poly.total_degree()):
        row = {tuple(i+j for i,j in zip(mon,alpha)):cij for alpha,cij in entries if cij}
        while row:
            lead = min(row)
            if lead not in pivots:
                inv = pow(row[lead],-1,prime)
                pivots[lead] = {m:val*inv%prime for m,val in row.items()}
                break
            scale = row[lead]
            for m,val in pivots[lead].items():
                new = (row.get(m,0)-val*scale)%prime
                if new:
                    row[m] = new
                else:
                    row.pop(m,None)
assert len(pivots) == 286
print("Rank of degree-ten multiples modulo 32003 and over Q:",len(pivots))

# Only after computing the five coordinates and certifying rank, compare
# the result with the independent interpolation originally in Appendix A.
from HitchinLanglands_jets_v4 import lifted_jet, c as old_c
assert S.expand(correction-(2176*u**2-124*u*v-276*u*w-84*u*z)) == 0
for left, right in zip(adjusted, lifted_jet(), strict=True):
    assert S.expand(left-right.subs(old_c,0)) == 0
print("All five coordinates agree exactly with interpolation on c=0.")
