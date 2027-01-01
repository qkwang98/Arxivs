"""Two independent checks for sections 9, 10 and Appendix A.

Run alongside HitchinLanglands_jets_v4.py with Python 3.9+ and SymPy.
The counts use integers, and the Groebner basis uses rational coefficients.
These checks concern the proposed local algebra and polynomial examples.
"""
from itertools import combinations_with_replacement
from math import comb

from sympy import QQ, groebner
from HitchinLanglands_jets_v4 import lifted_jet, u, v, w, z, c


def block(size, degree):
    """Number of monomials of the given degree in a block of variables."""
    if not size:
        return int(degree == 0)
    return comb(size + degree - 1, degree)


def count(n, g, k, power):
    """Count monomials below the closed Newton polyhedron at this power.

    Use the number of quadratic factors obtainable by fractional allocation.
    For fixed c-, u- and v-degrees, sum over z by the hockey-stick identity.
    """
    N = (2*n-1)*(g-1)
    r, s = N-g-k, k-1
    d = n*power
    total = 0
    for x in range(2*power):
        for i in range(d-x):
            u_count = block(r, i)
            for j in range(d-x-i if s else 1):
                ell = x+i+j
                twice_capacity = min(2*(x+i), 2*(x+j), ell)
                min_z = max(0, d-ell-(n-2)*twice_capacity//2)
                total += u_count*block(s, j)*comb(g+min_z-1, g)
    return total


def check_volume(n, g, k):
    """Recover the normalised volume without any integration.

    The closed simplex of degree <= n and its intersection with the
    Newton polyhedron are lattice polytopes. The latter is the convex
    hull of the exponents of the quadratic generators and the pure
    n-th powers. Their lattice-count difference is a polynomial of
    degree N by Ehrhart's theorem. Its N-th difference is the desired
    normalised volume of the bounded complement.
    """
    N = (2*n-1)*(g-1)
    values = [count(n, g, k, a) for a in range(N+2)]
    for _ in range(N):
        values = [b-a for a, b in zip(values, values[1:])]
    expected = n**g*sum(comb(N-g, j)*(n-1)**max(j-k, k-1-j)
                        for j in range(N-g+1))
    assert values == [expected, expected], (n,g,k,values,expected)
    return expected


def check_obstruction():
    """Use a Groebner basis instead of truncated row reduction for A.2."""
    jet = lifted_jet()
    polys = [a.subs(c, 0) for a in jet[:3]+[v*jet[3]-u*jet[4]]]
    G = groebner(polys, u, v, w, z, domain=QQ, order='grevlex')
    leading = [p.LM(order=G.order).exponents for p in G.polys]

    def standard(monomial):
        for leading_term in leading:
            if all(monomial.count(j) >= e for j, e in enumerate(leading_term)):
                return False
        return True

    result = [sum(standard(m) for m in combinations_with_replacement(range(4), d))
              for d in range(11)]
    assert result == [1, 4, 10, 17, 22, 22, 17, 10, 4, 1, 0]
    assert sum(result) == 108
    return result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without the -O flag to keep assertions active.')
    case_count = 0
    for rank, genus in [(3,2), (3,3), (4,2), (5,2), (6,2), (3,4), (4,3)]:
        row = [check_volume(rank, genus, index)
               for index in range(1, 1+(rank-1)*(genus-1))]
        case_count += len(row)
        print('Rank', rank, 'genus', genus, 'all positive k in order', row)
    print('Ehrhart volume checks', case_count)
    print('Obstruction Hilbert function from Groebner basis over Q', check_obstruction())
