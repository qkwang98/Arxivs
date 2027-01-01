"""Independent checks for Section 4.3 and 4.4 using exact polynomial matrices.

Run with Python and SymPy, without -O. For each small Jordan partition,
build split strings with disjoint reduced divisors in the affine line,
conjugate by a unimodular change of frame, and read cokernel torsion
from Smith normal forms over QQ[t]. Tests the identities on these
examples, not the existence or geometry of specialisations.
"""
from sympy import Matrix, QQ, Poly, eye, prod, symbols, zeros
from sympy.matrices.normalforms import smith_normal_form

t = symbols("t")


def partition(n, bound):
    if n == 0:
        yield ()
    else:
        for length in range(1, min(bound, n)+1):
            for tail in partition(n-length, length):
                yield (length,) + tail


def test(strings):
    s = max(strings)
    occupied = sorted(set(strings))
    prev = dict(zip(occupied, [0]+occupied))
    defects = {j: 1+j % 2 if j not in strings else 0 for j in range(1, s)}
    # The j-th arrow has roots 2j, ... , 2j+defects[j]-1.
    arrows = {j: prod(t-(2*j+r) for r in range(defects[j]))
              for j in defects}
    for L in occupied:
        sizes = [min(L, v) for v in strings]
        n = sum(sizes)
        J = zeros(n, n)
        row = 0
        for i, (size, full_length) in enumerate(zip(sizes, strings)):
            for j in range(1, size):
                selected = strings.index(full_length) == i and j > prev[full_length]
                J[row+j-1, row+j] = arrows[j] if selected else 1
            row += size
        # Do not assume diagonal minors are already in Smith form.
        T = eye(n)
        for i in range(1, n):
            T[i, i-1] = (i % 3)-1
        P = T*(J**(L-1))*T.inv()
        S = smith_normal_form(P, domain=QQ.poly_ring(t))
        inv = [x for x in S.diagonal() if x != 0]
        assert len(inv) == sum(size == L for size in sizes)
        determinant = Poly(prod(inv), t).monic()
        expected = Poly(prod(arrows[j] for j in range(prev[L]+1, L)), t).monic()
        assert expected == determinant
        assert determinant.degree() == sum(defects[j] for j in range(prev[L]+1, L))
    return len(occupied)


if __name__ == "__main__":
    assert __debug__
    partitions = tests = 0
    for rank in range(2, 13):
        for strings in partition(rank, rank):
            tests += test(strings)
            partitions += 1
    print("Smith form checks passed for", tests, "truncated powers across",
          partitions, "partitions, ranks 2..12.")
