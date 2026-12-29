#!/usr/bin/env python3
"""Exact arithmetic checks for the matrix construction and connected sums.

Run with python3 anc/check_matrices.py (Python 3.8+, standard library only).
This checks finite counts. The algebraic arguments are in the manuscript.
No matrix of size comparable to the length of the algebra is constructed.
"""

from functools import lru_cache
from math import comb, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def exact(a, b):
    q, remainder = divmod(a, b)
    check(remainder == 0, "Inexact division of {} by {}".format(a, b))
    return q


def frames(n, r):
    """Ordered independent r-tuples in the binary vector space of dimension n."""
    return prod(2**n - 2**j for j in range(r))


@lru_cache(None)
def gauss(n, r):
    if not 0 <= r <= n:
        return 0
    return exact(frames(n, r), frames(r, r))


def rank_count(m, n, r):
    return exact(frames(m, r) * frames(n, r), frames(r, r))


# For m-by-n matrices with m <= n and a fixed H of rank h, the entry D[r][s]
# counts matrices X of rank r for which X+H has rank s.
def rank_one_table(m, n, h):
    """Solve the double count of edges X -> X + (rank-one matrix)."""
    b = [(2**m - 2**r) * (2**n - 2**r) for r in range(m + 1)]
    c = [0] + [(2**r - 1) * 2**(r - 1) for r in range(1, m + 1)]
    a = [b[0] - b[r] - c[r] for r in range(m + 1)]
    d = [[0] * (m + 1) for _ in range(m + 1)]
    d[0][h] = 1
    for r in range(m):
        for s in range(m + 1):
            z = (a[s] - a[r]) * d[r][s]
            if s > 0:
                z += b[s - 1] * d[r][s - 1]
            if s < m:
                z += c[s + 1] * d[r][s + 1]
            if r > 0:
                z -= b[r - 1] * d[r - 1][s]
            d[r + 1][s] = exact(z, c[r + 1])
    return d


def kernel_table(m, n, h):
    """Invert the Gaussian moments of (dim ker X, dim ker(X+H))."""
    d = [[0] * (m + 1) for _ in range(m + 1)]
    for r in range(m + 1):
        for s in range(m + 1):
            u, v = n - r, n - s
            # Mark U <= ker X and V <= ker(X+H), with dim(U intersect V)=t.
            moment = 0
            for t in range(max(0, u + v - n), min(n - h, u, v) + 1):
                choices = (gauss(n - h, t) * gauss(n - t, u - t)
                           * gauss(n - u, v - t) * 2**((u - t) * (v - t)))
                moment += choices * 2**(m * (n - u - v + t))
            # The coefficient of the unknown d[r][s] is one.
            known = sum(gauss(n - i, u) * gauss(n - j, v) * d[i][j]
                        for i in range(r + 1) for j in range(s + 1)
                        if (i, j) != (r, s))
            d[r][s] = moment - known
    return d


def verified_table(m, n, h):
    check(0 <= h <= m <= n, "Invalid matrix size or shift rank")
    d = rank_one_table(m, n, h)
    check(d == kernel_table(m, n, h), "Two rank tables differ")
    for r, row in enumerate(d):
        check(sum(row) == rank_count(m, n, r), "Incorrect rank distribution")
        for s, value in enumerate(row):
            check(value == d[s][r] and value >= 0, "Symmetry or sign error")
    check(sum(map(sum, d)) == 2**(m*n), "Incorrect matrix count")
    return d


def shift(n, h):
    """Row-major bit encoding of the matrix with h leading diagonal ones."""
    return sum(1 << (i * n + i) for i in range(h))


def binary_rank(x, m, n):
    """Eliminate rows over F_2, using the highest set bit as pivot."""
    basis = {}
    for _ in range(m):
        row = x & ((1 << n) - 1)
        x >>= n
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def small_checks():
    for m, n in [(2, 3), (3, 3), (3, 4), (4, 4)]:
        ranks = [binary_rank(x, m, n) for x in range(1 << (m*n))]
        for h in range(m + 1):
            H = shift(n, h)
            direct = [[0] * (m + 1) for _ in range(m + 1)]
            for x, r in enumerate(ranks):
                direct[r][ranks[x ^ H]] += 1
            check(direct == verified_table(m, n, h), "Exhaustive count differs")
    print("Small matrices: 16 exhaustive rank tables agree with both methods.")
    # Use the final 4-by-4 list for an independent check of the constant classes.
    check_small_classes(ranks)


def check_small_classes(ranks):
    """Repeat the construction in size 4 with top degrees 7 and 6.

    Compare the products of equal pairing rows with the predicted set of
    coordinate classes. XOR denotes addition of binary matrices.
    """
    H = shift(4, 3)
    indices = range(len(ranks))
    generators = [a for a in indices if ranks[a] <= 1]

    def row(i, x):
        j = 7 - i
        return tuple((k, y) for k, y in ((j, x), (j - 1, x ^ H))
                     if ranks[y] <= k)

    found = set()
    for i in range(4, 7):
        for x in indices:
            v = row(i, x)
            if not v or v != row(i + 1, x ^ H):
                continue
            for a in generators:
                # The two inverse Euler factors differ. If the common row
                # survives, it gives one class up to a nonzero scalar.
                w = row(i + 1, x ^ a)
                check(w == row(i + 2, x ^ H ^ a), "Inconsistent product")
                check(len(w) <= 1, "Expected a single coordinate")
                found.update(w)
    expected = {(k, x) for k in range(2) for x in indices
                if ranks[x] <= k and ranks[x ^ H] >= k + 2}
    check(found == expected, "Small constant classes differ")
    print("4-by-4 comparison of pairing rows: {} classes.".format(len(found)))


def bareiss(matrix):
    """Fraction-free determinant over Z with row interchanges."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = exact(a[k][k] * a[i][j] - a[i][k] * a[k][j],
                                previous)
            a[i][k] = 0
        previous = a[k][k]
    return sign * a[-1][-1]


def modular_rank(matrix, p):
    """Rank of the rectangular incidence matrix itself over F_p."""
    a = [[x % p for x in row] for row in matrix]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][j], p - 2, p)
        for i in range(r + 1, len(a)):
            if a[i][j]:
                factor = a[i][j] * inv % p
                a[i] = [(x - factor * y) % p for x, y in zip(a[i], a[r])]
        r += 1
    return r


def cubic_checks():
    ranks = [binary_rank(x, 3, 3) for x in range(512)]
    T = [x for x in range(512) if ranks[x] <= 1]
    expected = [(148, 50, 2**111 * 3**15 * 5**13),
                (100, 50, 2**75 * 3**28 * 5**2 * 11**4),
                (42, 34, 2**31 * 3**3 * 5**2 * 7),
                (28, 28, 2**16 * 3**2)]
    print("3-by-3 cubic blocks: h, rows, columns, rank mod 5, rank mod 7, det(M^T M)")
    for h in range(4):
        H = shift(3, h)
        columns = [x for x in T if ranks[x ^ H] <= 2]
        position = {x: j for j, x in enumerate(columns)}
        M = []
        for a in T:
            for b in T:
                c = H ^ a ^ b
                if a <= b <= c and ranks[c] <= 1:
                    row = [0] * len(columns)
                    for x in (a, b, c):
                        row[position[x]] += 1  # Include repetitions.
                    M.append(row)
        transposed = list(zip(*M))
        gram = [[sum(x*y for x, y in zip(u, v)) for v in transposed]
                for u in transposed]
        determinant = bareiss(gram)
        r5, r7 = modular_rank(M, 5), modular_rank(M, 7)
        print(h, len(M), len(columns), r5, r7, determinant)
        check((len(M), len(columns), determinant) == expected[h], "Cubic block differs")
        check(r5 == r7 == len(columns), "Nonmaximal modular rank")
        if h == 3:
            check(abs(bareiss(M)) == 768, "Square block determinant differs")


def connected_sum(n, d, e, a):
    """Attach C_a = C[x,y]/(x^2,y^a) to an algebra with d-constant socle."""
    return n + 2*a - 2, d + 3*a - 3 + 2*e, e + 2


def main():
    small_checks()
    cubic_checks()
    D = verified_table(6, 6, 3)
    print("6-by-6 joint rank table (shift rank 3):")
    for row in D:
        print(" ".join("{:11d}".format(x) for x in row))
    counts = [rank_count(6, 6, r) for r in range(7)]
    print("Rank counts:", counts)
    check(counts == [1, 3969, 2542806, 326932200, 8543828160,
                     39687459840, 20158709760], "Rank counts differ")
    n = 2 * sum((6-r) * counts[r] for r in range(6))
    e = 1 + counts[1]
    beta = comb(e, 2)
    explicit = 2**18 * frames(3, 3)
    check((n, e, beta) == (115532207670, 3970, 7878465), "Size mismatch")
    check(explicit == D[3][6] == 44040192, "Explicit family size differs")
    check(explicit - beta == 36161727, "Initial gap differs")
    layers = [sum(sum(row[k+2:]) for row in D[:k+1]) for k in range(4)]
    check(layers == [1, 3942, 2370816, 230694912], "Class counts differ")
    K = sum(layers)
    d = n - 1 - K + beta
    gap = n - 1 - d
    check((K, d, gap) == (233069671, 115307016463, 225191206), "Gap mismatch")
    print("Length, embedding dimension, exterior square:", n, e, beta)
    print("Explicit family, preliminary gap:", explicit, explicit - beta)
    print("Layers, dim K, dim ker(d):", layers, K, K + 1)
    print("Derivations, exact gap:", d, gap)

    hilbert = [sum(counts[:min(j, 11-j)+1]) for j in range(12)]
    check(hilbert == hilbert[::-1] and sum(hilbert) == n, "Hilbert function differs")
    jets = [(j, hilbert[j], sum(layers[max(0, 11-j):])) for j in range(7, 12)]
    check(jets == [(7, 8873307136, 0), (8, 329478976, 230694912),
                   (9, 2546776, 233065728), (10, 3970, 233069670),
                   (11, 1, 233069671)], "Jet table differs")
    print("Jets (order, layer size, cumulative constants modulo scalars):", jets)
    for cols in range(6, 11):
        rectangular = verified_table(6, cols, 3)
        check(rectangular[3][6] >= explicit * 2**(3*(cols-6)),
              "Rectangular subfamily exceeds the full rank count")
    print("Rectangular family: both rank counts agree for 6 to 10 columns.")

    a = gap - 2*e + 1
    check(a == 225183267, "Wrong equality parameter")
    single = connected_sum(n, d, e, a)
    check(single == (115982574202, 115982574201, 3972), "Single sum differs")
    print("Equality with a = {} (length, derivations, embedding dimension):".format(a), single)

    # Cross-check the closed formula against 8,810 successive connected sums.
    q = 17620
    baseline = -gap + e*q + comb(q, 2)
    check(baseline == -16416 and baseline + 2*7606 + 1204 == 0,
          "Wrong fixed-socle-degree margin")
    repeated = n, d, e
    for a, copies in ((4, 7606), (3, 1204)):
        for _ in range(copies):
            repeated = connected_sum(*repeated, a)
    check(repeated == (115532258122, 115532258121, e + q), "Repeated sum differs")
    print("Equality in socle degree 11 (length, derivations, embedding dimension):", repeated)
    print("All checks passed.")


if __name__ == "__main__":
    main()
