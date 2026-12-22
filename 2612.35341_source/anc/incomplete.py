"""Exact Gröbner and prime intersection checks for the five extra supports.

Run in Python 3 with SymPy, without -O. All bases are over QQ, and hence
base-change to C. The geometric proof of primality is given in the paper.
"""
from functools import reduce
from itertools import product
from sympy import Poly, QQ, Symbol, diff, groebner, symbols

V = symbols("a:i")
a, b, c, d, e, f, g, h, i = V
R = (a*b*c, d*e*f, g*h*i)
C = (a*d*g, b*e*h, c*f*i)
u = Symbol("selector")

def base(polys, *params):
    return groebner(polys, *params, *V, order="lex", domain=QQ)

def intersection(left, right):
    basis = base([*(u*p for p in left), *((1-u)*p for p in right)], u)
    return [p for p in basis if not p.has(u)]

def component(letters, *relations):
    return [v for v in V if str(v) not in letters] + list(relations)

cases = {
 (1,0): [component(x+"defghi") for x in "abc"],
 (1,1): [component("aefhi"), component("bcdefghi", b*c+d*g)],
 (2,0): [component(x+y+"ghi") for x,y in product("abc","def")],
 (2,1): [*(component(x+y+"ghi") for x,y in product("bc","ef")),
         component("bcdghi", b*c+d*g), component("aefghi", a*g+e*f)],
 (2,2): [component("cfghi"), component("bcdfghi", b*c+d*g,b*h+d*f,c*f-g*h),
         component("acefghi", a*c+e*h,a*g+e*f,c*f-g*h)],
}
expected_sizes = [3,5,6,9,10]
extras = {(2,1): [b*e*f,c*e*f], (2,2): [d*(c*f-g*h),e*(c*f-g*h)]}
for ((r,k), components), size in zip(cases.items(), expected_sizes):
    F = sum(R[:r]) + sum(C[:k])
    J = base([diff(F,x) for x in V])
    assert len(J.polys) == size
    additions = extras.get((r,k), [])
    assert all(J.reduce(p)[1] == 0 for p in additions)
    candidate = [diff(F,x) for x in V if diff(F,x)] + additions
    assert len(candidate) == size
    assert {Poly(p,*V).LM(order="lex").exponents for p in candidate} == {
        p.LM(order="lex").exponents for p in J.polys
    }
    assert all(max(p.LM(order=J.order).exponents) <= 1 for p in J.polys)
    decomposed = base(reduce(intersection, components))
    assert list(J) == list(decomposed)
    gb = [base(I) for I in components]
    assert all(any(P.reduce(f)[1]!=0 for f in Q)
               for index,P in enumerate(gb) for j,Q in enumerate(gb) if j!=index)
    print(f"{r},{k}: square-free initial ideal, {size} basis elements, {len(gb)} incomparable primes")
