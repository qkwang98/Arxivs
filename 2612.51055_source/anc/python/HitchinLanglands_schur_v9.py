"""Independent integral checks of the rectangular Schur identity in Section 14.
Python 3.10 or later, SymPy. Run without -O.

Each generator is computed by the Weyl character formula, independently of
mixed-radix allocation, Gaussian recursion, Pieri and dual Jacobi-Trudi.
A Hermite normal form test over the integers checks the ideal itself.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, prod
from sympy import ZZ, Matrix, Poly, cyclotomic_poly, eye, symbols
from sympy.matrices.normalforms import hermite_normal_form

u = symbols('u')
one = Poly(1, u, domain=ZZ)
var = Poly(u, u, domain=ZZ)


@lru_cache(None)
def factor(j):
    return var**j - one


@lru_cache(None)
def cyclo(j):
    return Poly(cyclotomic_poly(j,u),u,domain=ZZ)


@lru_cache(None)
def denominator(n):
    return prod((factor(j)**(n-j) for j in range(1,n)), start=one)


def schur(shape):
    n = len(shape)
    assert all(shape[i]>=shape[i+1] for i in range(n-1))
    p = var**sum(i*a for i,a in enumerate(shape))
    for j in range(n):
        for i in range(j):
            p *= factor(shape[i]-shape[j]+j-i)
    return p.exquo(denominator(n))


def prediction(n, L, R):
    a,b = divmod(R,L)
    p = var**(L*comb(a,2)+a*b)
    for h in range(2,n+1):
        if R%h > L*(n%h):
            p *= cyclo(h)
    return p


def unit_ideal(polys):
    # Modulo a monic polynomial g of degree d, Z[u]/(g) is free on
    # 1,...,u^(d-1). Compute the lattice spanned by the reductions of
    # each generator times this basis. The ideal is the unit ideal
    # exactly when this lattice is the full integer lattice.
    g = min(polys,key=lambda f:f.degree())
    assert g.LC()==1
    d = g.degree()
    if d==0:
        assert g==one
        return False
    cols=[]
    for f in polys:
        a = f.rem(g)
        for _ in range(d):
            if a.is_zero:
                break
            cols.append([a.nth(i) for i in range(d)])
            a = (a*var).rem(g)
    assert cols and hermite_normal_form(Matrix(cols).T)==eye(d)
    return True


def run():
    assert __debug__
    cases=shapes=nontrivial=0
    for n in range(1,8):
        for L in range(1,6):
            groups=[[] for _ in range(n*L+1)]
            for rev in combinations_with_replacement(range(L+1),n):
                groups[sum(rev)].append(schur(rev[::-1]))
                shapes+=1
            for R,polys in enumerate(groups):
                d = prediction(n,L,R)
                nontrivial+=unit_ideal([p.exquo(d) for p in polys])
                cases+=1
    print('Rectangular Schur ideals for ranks 1..7 and widths 1..5:',cases)
    print('Schur polynomials checked by Weyl specialisation:',shapes)
    print('Cases requiring a positive-degree Hermite lattice test:',nontrivial)
    print('All integral ideal checks passed.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    run()
