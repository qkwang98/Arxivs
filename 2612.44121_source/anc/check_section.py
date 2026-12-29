#!/usr/bin/env python3
"""Checks for the length-31752 example. Python 3.9+, no dependencies.

This file checks the arithmetic in the proof. Incidence ranks use eigenvalues
with multiplicities and not floating-point singular values. The large algebra
is never materialized. For a second count of the exceptional 3-spaces pass
--enumerate.
All matrices built by the default checks are at most 28 by 28.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import sys


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def grass(n, k):
    if not 0 <= k <= n:
        return 0
    return grass(n-1, k-1) + (2**k)*grass(n-1, k) if n else 1


def gf2span(seq):
    sp = {0}
    for v in seq:
        sp |= {v ^ w for w in sp}
    return tuple(sorted(sp))



def check_planes():
    # Build triples of distinct nonzero vectors rather than echelon matrices.
    planes = {W for basis in combinations(range(1, 128), 3)
              if len(W := gf2span(basis)) == 8}
    require(len(planes) == grass(7, 3), "not all 3-spaces")
    c = [1] * 128
    c[0] -= 8 + 1001
    for v in [1, 2, 4, 8, 16]:
        c[v] += 1001
    c[32] -= 1001
    zeros = [W for W in planes if sum(c[v] for v in W) == 0]
    types = [sum((32 in W) == state for W in zeros) for state in (False, True)]
    require(types == [2530, 10], "exceptional planes")
    return len(zeros)


def determinant(a):
    # Exact rational Gaussian elimination, not modular elimination.
    rows = [list(map(Fraction, row)) for row in a]
    n = len(rows)
    require(all(len(r) == n for r in rows), "nonsquare block")
    det = Fraction(1)
    for i in range(n):
        pivot = next(j for j in range(i, n) if rows[j][i])
        if i != pivot:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            det = -det
        det *= rows[i][i]
        for j in range(i+1, n):
            coeff = rows[j][i]/rows[i][i]
            rows[j] = [x - coeff*y for x, y in zip(rows[j], rows[i])]
    require(det.denominator == 1, "nonintegral determinant")
    return int(det)


def cubics():
    sizes, dets = [], []
    for r in range(4):
        ground = tuple(range(2**r))
        # Generate the columns from independent data (a subspace and a point).
        sub = {gf2span(q) for q in product(ground, repeat=2)}
        col = [(H, v) for H in sorted(sub) for v in ground
               if gf2span(H + (v,)) == ground]
        rows = []
        for t in product(ground, repeat=3):
            if tuple(sorted(t)) != t or gf2span(t) != ground:
                continue
            row = [0]*len(col)
            for i, v in enumerate(t):
                key = (gf2span(t[:i]+t[i+1:]), v)
                row[col.index(key)] += 1
            rows.append(row)
        sizes.append(len(col))
        dets.append(abs(determinant(rows)))
    require(sizes == [1, 3, 10, 28] and dets == [3, 3, 12, 768], "cubics")
    print("Cubic block sizes and absolute determinants:", list(zip(sizes, dets)))
    return sizes


def check_projectors():
    # In rank 3 the labels are (v, phi) with phi(v)=1.
    def dot(u, v):
        return bin(u & v).count("1") % 2
    labels = [(v, f) for v in range(1, 8) for f in range(1, 8) if dot(v, f)]
    T = [[dot(t, v)*dot(f, s) for v, f in labels] for s, t in labels]
    M = [[T[i][j]*int(s != v and t != f) for j, (v, f) in enumerate(labels)]
         for i, (s, t) in enumerate(labels)]
    for i, j in product(range(28), repeat=2):
        require(sum(T[i][k]*M[k][j] for k in range(28)) == 1+2*(i == j),
                "TM=J+2I")
    require(abs(determinant(M)) == 768, "projector determinant")


def main():
    h = [grass(7, i) for i in range(8)]
    size = sum(h)
    require(h == h[::-1] and size == 29212, "lattice size")
    # Mobius function of the subspace lattice, for the Frobenius determinant.
    for n in range(8):
        require(sum(grass(n, k)*(-1)**k*2**comb(k, 2) for k in range(n+1))
                == int(n == 0), "Mobius identity")
    require(sum((2*i-7)*count for i, count in enumerate(h)) == 0, "degree")
    zeros = 5*(grass(6, 2) - 5*grass(5, 1) + comb(5, 2)) + comb(5, 2)
    require(zeros == 2540, "inclusion-exclusion")
    if "--enumerate" in sys.argv:
        require(check_planes() == zeros, "enumeration")
        print("Independent enumeration passed.")
    print("Lattice levels:", h)
    print("Zero branches:", zeros, "nonzero branches:", size-zeros)
    sizes = cubics()
    check_projectors()
    require(sum(s*h[i] for i, s in enumerate(sizes)) == comb(130, 3), "triples")

    # Gram identity: U_i^t U_i = U_{i-1} U_{i-1}^t + delta_i I.
    mult, ranks = {}, []
    for i in range(4):
        d = 2**(7-i) - 2**i
        mult = {x+d: count for x, count in mult.items()}
        mult[d] = h[i] - (h[i-1] if i else 0)
        require(sum(mult.values()) == h[i], "spectrum dimension")
        require(sum(x*c for x, c in mult.items()) == h[i]*(2**(7-i)-1), "trace")
        det11 = prod(pow(x, count, 11) for x, count in mult.items()) % 11
        require(det11 != 0 and 1001 % 11 == 0, "modular certificate")
        ranks.append(h[i])
        print("Gram", i, "eigenvalue:multiplicity", mult, "det mod 11", det11)
    ranks += ranks[:3][::-1]
    dims = [a+b for a, b in zip(h+[0], [0]+h)]
    qranks = [a+b for a, b in zip(ranks+[0], [0]+ranks)]
    require(qranks == [min(a, b) for a, b in zip(dims, dims[1:])], "Lefschetz")
    hilbert = [a-b for a, b in zip(dims, [0]+qranks)]
    small = sum(hilbert)
    n = size + zeros
    V = 128
    e = V - 1
    kernel_m = n-small-(1+e)
    omega = n-1-kernel_m+comb(e, 2)
    require(omega == small+comb(V, 2), "Euler formula")
    require(omega == 2*size+comb(V, 2)-2*sum(ranks), "Leibniz bound")
    require((n, small, omega, kernel_m) == (31752, 23622, 31750, 8002), "dimensions")
    print("Weighted ranks:", ranks, "sum:", sum(ranks))
    print("H(A/t^2):", hilbert, "length:", small)
    print("dim A:", n, "dim Der(A):", omega, "gap:", n-1-omega)
    print("dim ker d:", kernel_m+1, "dim Omega/dA:", comb(e, 2))

    # Additional jet consequences, using the identities proved in Section 6.
    hquot = hilbert[:5]
    hquot[2] += 1
    hquot[3] += e
    require(sum(hquot) == n-kernel_m, "jets of A/K")
    D = [e] + [sum(hquot[1:j+1])+comb(e, 2) for j in range(2, 5)]
    require(D == [127, 10795, 22606, 31750], "jet dimensions")
    require(n-sum(h[:5]) == 5335 == kernel_m-h[2], "tail of A")
    L = comb(e+1, 2) - h[2]
    print("H(A/K):", hquot, "dim D_j:", D)
    print("H(Omega):", [b-a for a, b in zip([0]+D, D)])
    require((L, omega-e+L, omega-e+L-(n-2)) == (5461,37084,5334), "last lift")
    print("descent obstruction L:", L, "dim Der(A/Soc):", omega-e+L)
    print("All checks passed.")


if __name__ == "__main__":
    main()
