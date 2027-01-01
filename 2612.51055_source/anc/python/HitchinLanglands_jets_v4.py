"""Exact genus-two cubic-jet calculation. Requires Python 3 and SymPy.

Run with python HitchinLanglands_jets_v4.py. All linear algebra here is over
the rationals. The zero set test for the four homogeneous forms concerns
the restriction of the cubic to the pencil. The five-variable test computes
a polynomial representative, not the higher jets of the actual Hitchin map.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

from sympy import discriminant, Matrix, Poly, binomial, expand, symbols

x, y, u, v, c, z, w = symbols("x y u v c z w")
f = 1 + x*(x-1)*(x-2)*(x-3)*(x-4)
assert discriminant(f, x) == 38569
assert Poly(f, x).is_sqf
F = x*(x-1)
G = (4*x-11)*F
H = y - 1
q = 3*F*(x-4)
basis = [1, x, F, G, H]


def normal_form(value):
    """Coefficients of an affine function on the curve in x^i y^j, j < 2."""
    remainder = Poly(expand(value), y).rem(Poly(y**2-f, y))
    return Poly(remainder.as_expr(), x, y).as_dict()


def lifted_jet():
    """Solve the incidence constraints at u=H and v=-G degree by degree."""
    jet = [0, 0, c**2, c*u, c*v]
    for d in range(4):
        columns = [normal_form(b * H**i * (-G)**(d-i))
                   for b in basis for i in range(d+1)]
        target = [normal_form(binomial(3, d)*binomial(3-d, j)*x**j*q**d)
                  for j in range(4-d)]
        indices = sorted({t for val in columns+target for t in val})
        matrix = Matrix([[val.get(t, 0) for val in columns+target]
                         for t in indices])
        sol, pivots = matrix.rref()
        assert all(i < len(columns) for i in pivots)
        assert len(columns)-len(pivots) == d
        for row, col in enumerate(pivots):
            b, i = divmod(col, d+1)
            jet[b] += u**i * v**(d-i) * sum(
                sol[row, len(columns)+j]*z**(3-d-j)*w**j for j in range(4-d))
    joint = sum(b*entry for b, entry in zip(basis, jet))
    xi = symbols('xi')
    residual = joint.subs({u:xi*H, v:-xi*G, c:0})-(z+w*x+xi*q)**3
    assert not normal_form(residual)
    return list(map(expand, jet))


def monomials(n, degree):
    for indices in combinations_with_replacement(range(n), degree):
        yield tuple(indices.count(j) for j in range(n))


def hilbert_entries(forms, variables, bound=10):
    """Row-reduce all monomial multiples modulo the (bound+1)st power.

    Pivots are ordered by increasing total degree and then lexicographically.
    The free columns in each degree give the associated graded dimensions.
    """
    n = len(variables)
    data = [{t: Fraction(a) for t, a in Poly(form, *variables).as_dict().items()}
            for form in forms]
    pivots = {}
    for degree in range(bound, -1, -1):
        for polynomial in data:
            low = min(map(sum, polynomial.keys()))
            if degree < low:
                continue
            for m in monomials(n, degree-low):
                row = {tuple(i+j for i, j in zip(t, m)): a
                       for t, a in polynomial.items() if sum(t)+sum(m) <= bound}
                while row:
                    first = min(row, key=lambda t: (sum(t), t))
                    if first not in pivots:
                        k = 1/row[first]
                        pivots[first] = {t: a*k for t, a in row.items()}
                        break
                    k = row[first]
                    for t, a in pivots[first].items():
                        b = row.get(t, 0)-k*a
                        if b:
                            row[t] = b
                        else:
                            row.pop(t, None)
    return [comb(n-1+i, i)-sum(sum(t) == i for t in pivots)
            for i in range(bound+1)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Run without the -O flag to keep assertions active.')
    jet = lifted_jet()
    for b, form in zip(basis, jet):
        print(f"Coordinate on {b}\n{form}\n")
    test = [t.subs(c, 0) for t in jet[:3]+[v*jet[3]-u*jet[4]]]
    dims = hilbert_entries(test, (u, v, z, w))
    print("Four homogeneous obstruction equations", dims, flush=True)
    assert dims == [1, 4, 10, 17, 22, 22, 17, 10, 4, 1, 0]
    values = hilbert_entries(jet, (c, u, v, z, w))
    print("Five polynomial representatives", values)
    assert values == [1, 5, 12, 21, 26, 26, 19, 11, 4, 1, 0]
    print("Local length of the polynomial representative", sum(values))
