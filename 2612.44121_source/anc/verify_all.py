#!/usr/bin/env python3
"""Jets, differential constants and vector fields on fat points
Finite checks for the examples and both equality constructions.

Run with Python 3.9 or later:  python3 verify_all.py
The program uses only the standard library. No data downloads are required.
All tests run by default, including exhaustive subspace counts, the rational
ranks of the four blocks in Appendix B and independent tests for Appendix C.
An arithmetic discrepancy raises an exception, even under python3 -O.

The inputs and formulas come from the article. The program checks their
finite arithmetic, including the two rank certificates for compression.
It neither constructs a multiplication table of the largest algebra nor
verifies the general algebraic arguments.

Binary vectors are integer masks, with bit 0 corresponding to e_1. XOR
implements addition in the binary index spaces. All dimensions in the
summary refer to the complex algebras. Delta = dim Der(A) - dim A + 1.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt, prod
from typing import NamedTuple


class Result(NamedTuple):
    name: str
    n: int     # length
    d: int     # dimension of the space of derivations
    e: int     # embedding dimension

    @property
    def delta(self):
        return self.d - self.n + 1


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


@lru_cache(None)
def grass(n, k):
    """Number of k-dimensional subspaces of the binary n-space."""
    if not 0 <= k <= n:
        return 0
    return grass(n-1, k-1) + 2**k * grass(n-1, k) if n else 1


def span(seq):
    """Sorted elements of the span of a sequence of binary vectors."""
    space = {0}
    for v in seq:
        space |= {v ^ w for w in space}
    return tuple(sorted(space))


# 1. The full subspace lattice, tangent branches and jets (Sections 4-6).
# ----------------------------------------------------------------------


def check_planes():
    # Build triples of distinct nonzero vectors rather than echelon matrices.
    planes = {W for basis in combinations(range(1, 128), 3)
              if len(W := span(basis)) == 8}
    check(len(planes) == grass(7, 3), "not all 3-spaces")
    c = [1] * 128
    c[0] -= 8 + 1001
    for v in [1, 2, 4, 8, 16]:
        c[v] += 1001
    c[32] -= 1001
    zeros = [W for W in planes if sum(c[v] for v in W) == 0]
    types = [sum((32 in W) == state for W in zeros) for state in (False, True)]
    check(types == [2530, 10], "exceptional planes")
    return len(zeros)


def determinant(a):
    # Exact Gaussian elimination over Q.
    rows = [list(map(Fraction, row)) for row in a]
    n = len(rows)
    check(all(len(r) == n for r in rows), "nonsquare block")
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
    check(det.denominator == 1, "nonintegral determinant")
    return int(det)


def cubics():
    sizes, dets = [], []
    for r in range(4):
        ground = tuple(range(2**r))
        # Generate the columns from independent data (a subspace and a point).
        sub = {span(q) for q in product(ground, repeat=2)}
        col = [(H, v) for H in sorted(sub) for v in ground
               if span(H + (v,)) == ground]
        rows = []
        for t in product(ground, repeat=3):
            if tuple(sorted(t)) != t or span(t) != ground:
                continue
            row = [0]*len(col)
            for i, v in enumerate(t):
                key = (span(t[:i]+t[i+1:]), v)
                row[col.index(key)] += 1
            rows.append(row)
        sizes.append(len(col))
        dets.append(abs(determinant(rows)))
    check(sizes == [1, 3, 10, 28] and dets == [3, 3, 12, 768], "cubics")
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
        check(sum(T[i][k]*M[k][j] for k in range(28)) == 1+2*(i == j),
                "TM=J+2I")
    check(abs(determinant(M)) == 768, "projector determinant")


def full_lattice():
    h = [grass(7, i) for i in range(8)]
    size = sum(h)
    check(h == h[::-1] and size == 29212, "lattice size")
    # Mobius function of the subspace lattice, for the Frobenius determinant.
    for n in range(8):
        check(sum(grass(n, k)*(-1)**k*2**comb(k, 2) for k in range(n+1))
                == int(n == 0), "Mobius identity")
    check(sum((2*i-7)*count for i, count in enumerate(h)) == 0, "degree")
    zeros = 5*(grass(6, 2) - 5*grass(5, 1) + comb(5, 2)) + comb(5, 2)
    check(zeros == 2540, "inclusion-exclusion")
    check(check_planes() == zeros, "enumeration")
    print("Enumeration by spanning triples agrees with inclusion-exclusion.")
    print("Lattice levels:", h)
    print("Zero branches:", zeros, "nonzero branches:", size-zeros)
    sizes = cubics()
    check_projectors()
    check(sum(s*h[i] for i, s in enumerate(sizes)) == comb(130, 3), "triples")

    # Gram identity: U_i^t U_i = U_{i-1} U_{i-1}^t + delta_i I.
    mult, ranks = {}, []
    for i in range(4):
        d = 2**(7-i) - 2**i
        mult = {x+d: count for x, count in mult.items()}
        mult[d] = h[i] - (h[i-1] if i else 0)
        check(sum(mult.values()) == h[i], "spectrum dimension")
        check(sum(x*c for x, c in mult.items()) == h[i]*(2**(7-i)-1), "trace")
        det11 = prod(pow(x, count, 11) for x, count in mult.items()) % 11
        check(det11 != 0 and 1001 % 11 == 0, "modular certificate")
        ranks.append(h[i])
        print("Gram", i, "eigenvalue:multiplicity", mult, "det mod 11", det11)
    ranks += ranks[:3][::-1]
    dims = [a+b for a, b in zip(h+[0], [0]+h)]
    qranks = [a+b for a, b in zip(ranks+[0], [0]+ranks)]
    check(qranks == [min(a, b) for a, b in zip(dims, dims[1:])], "Lefschetz")
    hilbert = [a-b for a, b in zip(dims, [0]+qranks)]
    small = sum(hilbert)
    n = size + zeros
    V = 128
    e = V - 1
    kernel_m = n-small-(1+e)
    omega = n-1-kernel_m+comb(e, 2)
    check(omega == small+comb(V, 2), "low-weight dimension count")
    check(omega == 2*size+comb(V, 2)-2*sum(ranks), "Leibniz bound")
    check((n, small, omega, kernel_m) == (31752, 23622, 31750, 8002), "dimensions")
    print("Weighted ranks:", ranks, "sum:", sum(ranks))
    print("H(A/t^2):", hilbert, "length:", small)
    print("dim A:", n, "dim Der(A):", omega, "shortfall:", n-1-omega)
    print("Non-scalar constants minus forms modulo exact forms:",
          kernel_m, "-", comb(e, 2), "=", kernel_m - comb(e, 2))
    print("dim ker d:", kernel_m+1, "dim Omega/dA:", comb(e, 2))

    # Additional jet consequences, using the identities proved in Section 6.
    hquot = hilbert[:5]
    hquot[2] += 1
    hquot[3] += e
    check(sum(hquot) == n-kernel_m, "jets of A/K")
    D = [e] + [sum(hquot[1:j+1])+comb(e, 2) for j in range(2, 5)]
    check(D == [127, 10795, 22606, 31750], "jet dimensions")
    check(n-sum(h[:5]) == 5335 == kernel_m-h[2], "tail of A")
    L = comb(e+1, 2) - h[2]
    print("H(A/K):", hquot, "dim D_j:", D)
    print("H(Omega):", [b-a for a, b in zip([0]+D, D)])
    check((L, omega-e+L, omega-e+L-(n-2)) == (5461, 37084, 5334), "last lift")
    print("Last obstruction rank L_8:", L, "dim Der(A/Soc):", omega-e+L)
    return Result("Full lattice", n, omega, e), small

# 2. Two sections of the deleted lattice and the bounds of Section 9.
#    Appendix B also gives a direct argument for the four block ranks.
# -------------------------------------------------------------------
def allspaces(n, k):
    """Reduced binary echelon form, with pivots read from low to high."""
    for piv in combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(piv[i]+1, n)
                if j not in piv]
        for bits in product(range(2), repeat=len(free)):
            b = [1 << x for x in piv]
            for (i, j), value in zip(free, bits):
                b[i] |= value << j
            yield span(b)


def add(d, x, a=1):
    d[x] = d.get(x, 0) + a


def sparse_rank(rows, p):
    """Sparse row elimination. Use p=None for the rationals."""
    P = {}
    for row in rows:
        a = {x: (v % p if p else Fraction(v)) for x, v in row.items()}
        a = {x: v for x, v in a.items() if v}
        while a:
            x = min(a)
            if x not in P:
                inv = pow(a[x], -1, p) if p else 1/a[x]
                P[x] = {k: (v*inv % p if p else v*inv) for k, v in a.items()}
                break
            c = a[x]
            for k, v in P[x].items():
                w = a.get(k, 0)-c*v
                if p:
                    w %= p
                if w:
                    a[k] = w
                else:
                    a.pop(k, None)
    return len(P)


def canonical(m, p):
    """Weight 3, projected index space of dimension m.
    Columns are (j,W) with j != p_axis and W not contained in the base.
    Basis in M_2 is b_W t^(2-dim W) minus its projection to the base.
    """
    top = 1 << m
    E = tuple(range(2*top))
    F = tuple(range(top))
    spaces = {span((x, y)) for x in E for y in E}

    def full(data):
        return span(x % top for x in data) == F

    cols = {(j, W) for j in E if j != top for W in spaces
            if W[-1] >= top and full(W+(j,))}
    # Use differences of all quadratic monomials with the same span.
    # This gives the full quadratic relation space before y_p is killed.
    groups = {}
    for a, b in combinations_with_replacement(E, 2):
        groups.setdefault(span((a, b)), []).append((a, b))
    rows = []
    for U, pairs in groups.items():
        for i in F:
            if not full((i,)+U):
                continue
            for pair in pairs[1:]:
                v = {}
                for (a, b), sign in [(pair, 1), (pairs[0], -1)]:
                    for j, k in [(a, b), (b, a)]:
                        if j == top:
                            continue
                        for z, coeff in [(i+top, 1), (i, -1)]:
                            W = span((k, z))
                            if W[-1] >= top:
                                add(v, (j, W), sign*coeff)
                check(v.keys() <= cols, "canonical columns")
                rows.append(v)
    r = sparse_rank(rows, p)
    M3 = 2**m if m < 3 else 7
    check((len(cols), r) == [(1, 0), (8, 6), (45, 41), (168, 161)][m],
          "Euler presentation")
    check(len(cols)-r == M3, "Euler injection in degree 3")
    print("Block", m, "columns", len(cols), "rank", r, "quotient", M3)
    return M3


def gram(n, p):
    # The upper half is dual to the lower half.
    spectrum = []
    for k in range((n-1)//2+1):
        diff = 2**(n-k)-2**k
        spectrum = [z+diff for z in spectrum]+[diff]
        check(all(z % p for z in spectrum), "noninvertible Gram matrix")
    print("Ambient dimension", n, "central Gram eigenvalues", spectrum, "prime", p)


pairs = [(-2, -2), (-2, -1), (-2, 0), (-1, 1), (0, 1), (2, 2)]
marks = [1, 2, 4, 8, 16, 32, 64, 15, 51, 85, 106]
weights = [2]*6+[-2, -1, 1, 1, 1]


def deleted_lattice():
    h = [grass(7, k) for k in range(8)]
    b = [2**k*grass(6, k) for k in range(7)]
    check(sum(h) == 29212 and sum(b) == 26387, "lattices")
    check(all(b[k] == grass(6, k)+63*grass(5, k-1) for k in range(7)),
          "character counts")
    for n in (5, 6):
        gram(n, 1009)
    gram(7, 11)
    check(all(1009 % d for d in range(2, 32)), "prime")
    check(all((128-2**i)%11 for i in range(7)), "averaging")

    # Section 9. Count truncated forms, relation parameters and syzygies.
    hilb7 = [sum(h[:i+1]) for i in range(5)]
    target = sum(hilb7[1:]) + comb(hilb7[1], 2)
    parameters = sum(hilb7[:4]) + sum(hilb7[1:3])
    syzygies = sum(hilb7[:2])
    principal = target - parameters + syzygies
    check((target, parameters, syzygies) == (52074, 20453, 129), "weight counts")
    check(principal == 31750, "principal bound")
    hilb6 = [sum(grass(6, k) for k in range(i+1)) for i in range(7)]
    check(hilb6 == [1, 64, 715, 2110, 2761, 2824, 2825], "six-space filtration")
    bound = sum(hilb6[:3]) + sum(hilb6[-1]-x for x in hilb6[3:])
    check(bound == 1560 and comb(56, 2) <= bound < comb(57, 2), "six-space bound")
    print("Principal section lower bound:", principal)
    print("Six-space bound on kappa:", bound)

    # Appendix B. Check the four blocks in two characteristics.
    print("Cubic relation blocks over Q")
    r = [canonical(i, None) for i in range(4)]
    print("Cubic relation blocks modulo 1009")
    check(r == [canonical(i, 1009) for i in range(4)], "block dimensions")
    check(sum(grass(6, i)*v for i, v in enumerate(r)) == sum(b[-3:]) == 12496,
          "M3 total")
    w, counts = [], []
    for j in range(5):
        w.append(2**(4-j)*sum((-1)**i*comb(6-j, i)*grass(6-j-i, 4-j-i)
                             for i in range(5-j)))
        counts.append(sum(sum(v) == 1 for selected in combinations(pairs, j)
                          for v in product(*selected)))
    z = sum(x*y for x, y in zip(w, counts))
    check((w, counts, z) == ([1936, 320, 52, 8, 1], [0, 2, 7, 26, 27], 1239),
          "graph zeros")
    # The dualizing module has 64 minimal generators.
    e = b[1]
    homogeneous = max(x+y for x, y in zip(b, b[1:]))
    kernel = (e+1)*b[-1] - sum(b[-2:])
    check((e, b[-1], homogeneous, kernel) == (126, 64, 21576, 6048),
          "deleted-lattice contributions")
    d = homogeneous + kernel
    check(d == 27624 and sum(b)+z == 27626, "length and derivations")
    print("Graph weights", w, "multiplicities", counts)
    print("Dualizing module count:", kernel, "+", homogeneous, "=", d)
    uniform = Result("Deleted, uniform", sum(b)+b[2], d, e)
    weighted = Result("Deleted, varying", sum(b)+z, d, e)

    # Count exceptional branches for the parent of the compressed section.
    check(all(len(span(c)) == 16 for c in combinations(marks, 4)), "4-independence")
    counts = [sum(sum(c) == 2 for c in combinations(weights, i)) for i in (1, 2, 3)]
    a = [grass(6, 2)-10*31+comb(10, 2), 31-9, 1]
    z2 = sum(x*y for x, y in zip(counts, a))
    check(counts == [6, 3, 33] and z2 == 2415, "compressed zeros")
    # Enumerate in echelon coordinates, checking the deleted sections and the parent.
    a1, a2 = [1]*128, [1]*128
    a1[0] -= 16+1009
    a2[0] -= 8+2002
    for i, (x, y) in enumerate(pairs):
        a1[1 << i] += 1009*x
        a1[64+(1 << i)] += 1009*y
    for u, v in zip(marks, weights):
        a2[u] += 1001*v
    totals = [0] * 5
    for k in range(8):
        for W in allspaces(7, k):
            totals[0] += 1
            totals[1] += 64 not in W
            totals[2] += 64 not in W and sum(a1[x] for x in W) == 0
            totals[3] += sum(a2[x] for x in W) == 0
            totals[4] += 64 not in W and len(W) == 4
    check(totals == [sum(h), sum(b), z, z2, b[2]], "enumeration")
    print("Echelon enumeration (full, deleted, varying zeros, parent zeros, uniform zeros):",
          totals)
    return uniform, weighted, sum(h) + z2


# 3. Compression (Section 8 and Appendix C).
#    First use centered generators and sparse elimination. Then use
#    differences y_a - y_1, a second enumeration and dense elimination.
# --------------------------------------------------------------------
def compression_certificate():
    """Independent check using centered variables and an auxiliary symmetric form.
    In characteristic 11, use the pointwise stabilizer
    of a fixed 3-space.  Entries f are indexed by (point, plane).
    """
    P = range(1, 128)
    p = 11

    def inv(a):
        return pow(a, -1, p)

    @lru_cache(None)
    def normal(tup):
        # Linear map on the span, identity on 0,...,7. Assign an unused
        # coordinate to every next independent point outside that span.
        tab = dict(enumerate(range(8)))
        for v in tup:
            if v not in tab:
                size = len(tab)
                tab.update({k ^ v: size ^ w for k, w in tab.items()})
        return tuple(tab[i] for i in tup)

    def orbits(k):
        if k == 0:
            yield ()
        else:
            for x in orbits(k-1):
                for v in P:
                    if normal(x+(v,)) == x+(v,):
                        yield x+(v,)

    @lru_cache(None)
    def plane(label, a, b, c):
        base = (a,) if label == "f" else ()
        return (label, min(normal(base+(u, v))
                           for u, v in permutations((b, c, b ^ c), 2)))

    def pair(a, b):
        return ("h", min(normal((a, b)), normal((b, a))))

    def through(b):
        for v in P:
            if v < (v ^ b):
                yield v

    def append_H(row, a, b, factor):
        if a == b:
            for j in through(a):
                add(row, plane("H", 0, a, j), factor*inv(3))
        else:
            add(row, plane("H", 0, a, b), factor)

    def append_f(row, a, b, c):
        if b != c:
            add(row, plane("f", a, b, c))
        else:
            # 6 t y_b = 2 sum_{L contains b} b_L - q y_b.
            for j in through(b):
                add(row, plane("f", a, b, j), 2*inv(6))
            append_H(row, a, b, -inv(6))
            append_H(row, b, b, 7*inv(6*127))

    lines = {plane("H", 0, a, b) for a, b in orbits(2) if a != b}
    pairs_h = {pair(a, b) for a, b in orbits(2)}
    flags = {plane("f", a, b, c) for a, b, c in orbits(3) if b != c}
    triples = {min(normal(order) for order in permutations(x)) for x in orbits(3)}
    rows = []
    for _, (b, c) in sorted(lines):
        row = {}
        for a in P:
            add(row, plane("f", a, b, c))
        rows.append(row)
    for a, b, c in sorted(triples):
        row = {}
        for i, j, k in [(a, b, c), (b, c, a), (c, a, b)]:
            append_f(row, i, j, k)
            add(row, pair(j, k), -1)
        rows.append(row)
    check((len(lines), len(pairs_h), len(flags), len(triples)) ==
          (15, 44, 156, 207), "orbit counts")
    labels = flags | pairs_h | lines
    check(set().union(*(row.keys() for row in rows)) == labels, "labels")
    r = sparse_rank(rows, p)
    check(len(labels) == r == 215, "compression certificate")
    print("Alternative centered jet matrix:", len(rows), "x", len(labels), "rank", r, "mod", p)


def annihilator_certificate():
    # Test the linear terms in the original 128 coordinates.
    p = 10007
    check(all(p % d for d in range(2, 101)), "second prime")
    q = [1]*128
    q[0] -= 8+2002
    for v, w in zip(marks, weights):
        q[v] += 1001*w

    def alpha(T):
        return sum(q[v] for v in T)

    Z = [U for U in allspaces(7, 3) if alpha(U) == 0]
    Q = set(span((3, 12)))
    check(len(Z) == 2415 and all(not Q.issubset(T) for T in Z), "plane Q")
    rows = [dict.fromkeys(T, 1) for T in Z]
    # Each four-space has 16 superspaces, obtained by adding up to 3 vectors.
    for a, b in [(37, 81), (5, 112)]:
        W = span((3, 12, a, b))
        check(len(W) == 16, "4-space")
        family = {W}
        for size in (16, 32, 64):
            for T in list(family):
                if len(T) == size:
                    for v in range(1, 128):
                        if v == min(v ^ x for x in T) and v not in T:
                            family.add(tuple(sorted(T+tuple(x ^ v for x in T))))
        check(len(family) == 16, "interval")
        r = {}
        for T in family:
            c = 8-len(T).bit_length()
            coeff = (-1)**c * 2**comb(c, 2) * pow(alpha(T), -1, p)
            for x in T:
                add(r, x, coeff)
        check(sum(v*q[k] for k, v in r.items()) % p == 0, "q relation")
        rows.append(r)
    rr = sparse_rank(rows, p)
    check(rr == 127, "annihilator certificate")
    print("Annihilator (echelon enumeration): rank", rr, "mod", p)


def dense_rank(rows, p):
    """Normalize pivots starting at the last column."""
    pivots = {}
    for row in rows:
        a = [x % p for x in row]
        for j in range(len(a)-1, -1, -1):
            c = a[j]
            if not c:
                continue
            if j not in pivots:
                inv = pow(c, -1, p)
                pivots[j] = [(x*inv) % p for x in a[:j+1]]
                break
            b = pivots[j]
            for i in range(j+1):
                a[i] = (a[i] - c*b[i]) % p
    return len(pivots)


@lru_cache(None)
def label(vectors):
    """List all subset sums, replacing entries outside the fixed three-space by 8."""
    sums = [0]
    for v in vectors:
        sums += [u ^ v for u in sums]
    return tuple(min(8, x) for x in sums)


@lru_cache(None)
def flag(a, b, c):
    """a=0 indexes H, a>=2 indexes f. Enumerate the bases of the 2-space."""
    prefix = (a,) if a else ()
    return min(label(prefix+(i, j)) for i, j in permutations((b, c, b^c), 2))


@lru_cache(None)
def through(b):
    return tuple(j for j in range(1, 128) if j < (j ^ b))


def jet_test():
    p = 11
    # Lists of length <=3 meet at most 3 new directions outside the
    # fixed three-space. Use 6 bits for representatives, all 7 for sums.
    small = range(1, 64)
    h_vars = {flag(0, b, c) for b, c in combinations(small, 2)}
    f_vars = {flag(a, b, c) for a in range(2, 64)
              for b, c in combinations(small, 2)}
    keys = sorted(h_vars | f_vars)
    index = dict(zip(keys, range(len(keys))))
    triples = {}
    for t in combinations_with_replacement(range(2, 64), 3):
        orbit = min(label(v) for v in permutations(t))
        triples.setdefault(orbit, t)
    check((len(f_vars), len(h_vars), len(triples)) == (141, 15, 163), "orbit counts")
    inv3, inv6 = pow(3, -1, p), pow(6, -1, p)

    def add_h(row, a, b, coeff):
        if a == b:
            for j in through(a):
                row[index[flag(0, a, j)]] += coeff*inv3
        else:
            row[index[flag(0, a, b)]] += coeff

    def add_t(row, a, b, c, coeff):
        if b != c:
            row[index[flag(a, b, c)]] += coeff
            return
        for j in through(b):
            row[index[flag(a, b, j)]] += coeff*inv3
        add_h(row, a, b, -coeff*inv6)
        add_h(row, 1, b, coeff*inv6)

    def equation(a, b, c):
        row = [0]*len(keys)
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            add_t(row, i, j, k, 1)
            add_t(row, i, j, 1, -1)
            add_t(row, i, 1, k, -1)
            add_t(row, i, 1, 1, 1)
        return row

    rows = [equation(*t) for t in triples.values()]
    r = dense_rank(rows, p)
    check(len(keys) == r == 156, "four-jet test")
    print("Jet matrix:", len(rows), "x", len(keys), "rank", r, "mod", p)


def spaces(n, k):
    """Subspaces inside a hyperplane, then one nontrivial coset at a time."""
    if k == 0:
        yield (0,)
    elif n >= k:
        yield from spaces(n-1, k)
        for base in spaces(n-1, k-1):
            for v in range(2**(n-1), 2**n):
                if all(v <= (v^u) for u in base):
                    yield base + tuple(v^u for u in base)


def annihilator_test():
    marks = [1, 2, 4, 8, 16, 32, 64, 15, 51, 85, 106]
    weights = [2]*6 + [-2, -1, 1, 1, 1]
    q = [1]*128
    q[0] -= 8 + 2*1001
    for v, w in zip(marks, weights):
        q[v] += w*1001

    def alpha(T):
        return sum(q[v] for v in T)

    lattice = [T for k in range(8) for T in spaces(7, k)]
    Z = [T for T in lattice if alpha(T) == 0]
    check(len(lattice) == 29212 and len(Z) == 2415, "exceptional count")
    check(all(len(T)==8 and not (3 in T and 12 in T) for T in Z), "Q test")
    for p in (10007, 65537):
        check(all(p%d for d in range(2, isqrt(p)+1)), "primality")
        rows = [[int(i in T) for i in range(128)] for T in Z]
        for x, y in ((37, 81), (5, 112)):
            row = [0]*128
            superspaces = [T for T in lattice if all(i in T for i in (3, 12, x, y))]
            check(len(superspaces) == 16, "interval size")
            for T in superspaces:
                c = 8-len(T).bit_length()
                check(alpha(T)%p, "denominator")
                coeff = (-1)**c * 2**comb(c, 2)*pow(alpha(T), -1, p)
                for i in T:
                    row[i] += coeff
            check(sum(a*b for a, b in zip(q, row)) % p == 0, "q relation")
            rows.append(row)
        r = dense_rank(rows, p)
        check(len(rows) == 2417 and r == 127, "annihilator rank")
        print("Annihilator:", len(rows), "x 128, rank", r, "mod", p)
    return len(lattice) + len(Z)


def compression(parent_length, small):
    # The first argument comes from the echelon count, the second is
    # dim R/(q,t^2), common to the parent and the full lattice section.
    compression_certificate()
    jet_test()
    e = 126
    h2, h3, h4 = (grass(7, k) for k in (2, 3, 4))
    upper = e + comb(e, 2) + h2 + h3 + (h4 - h2)
    n = parent_length - 2
    check((n, upper) == (31625, 31623), "compressed dimensions")
    print("Before the annihilator test: n =", n, "and dim Der <=", upper)

    # The additional rank tests give equality in the upper bound.
    annihilator_certificate()
    check(annihilator_test() == parent_length, "parent length")
    parent_kappa = parent_length - small - 128
    exact_forms = parent_length - 1 - parent_kappa
    lower = exact_forms - 1 + comb(e, 2)
    check(exact_forms == 23749 and lower == upper, "compression lower bound")
    print("After the annihilator tests: lower bound =", lower, "and upper bound =", upper)
    return Result("Compression", n, lower, e)

# 4. Binary matrices, jet dimensions and connected sums (Sections 10-13).
#    Use the two rank counts of Section 11 and Appendix D.
# -----------------------------------------------------------------------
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
    """Attach C_a = C[x,y]/(x^2,y^a) to an algebra whose socle has zero differential."""
    return n + 2*a - 2, d + 3*a - 3 + 2*e, e + 2


def matrix_examples():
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
    print("Explicit family, lower bound on shortfall:", explicit, explicit - beta)
    print("Layers, dim K, dim ker(d):", layers, K, K + 1)
    print("Derivations, exact shortfall:", d, gap)

    hilbert = [sum(counts[:min(j, 11-j)+1]) for j in range(12)]
    check(hilbert == hilbert[::-1] and sum(hilbert) == n, "Hilbert function differs")
    jets = [(j, hilbert[j], sum(layers[max(0, 11-j):])) for j in range(7, 12)]
    check(jets == [(7, 8873307136, 0), (8, 329478976, 230694912),
                   (9, 2546776, 233065728), (10, 3970, 233069670),
                   (11, 1, 233069671)], "Jet table differs")
    print("Jets (order, layer size, cumulative constants modulo scalars)")
    for j, layer, constants in jets:
        print(f"  {j:2d} {layer:12d} {constants:12d}")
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
    return (Result("Binary matrices", n, d, e),
            Result("Equality, one sum", *single),
            Result("Equality, degree 11", *repeated))

# 5. Compare the computed invariants with the values in the paper.
# ---------------------------------------------------------------


def summary(rows):
    # Each tuple lists (length, number of fields, embedding dimension, Delta).
    expected = [
        (31752, 31750, 127, -1),
        (28991, 27624, 126, -1366),
        (27626, 27624, 126, -1),
        (31625, 31623, 126, -1),
        (115532207670, 115307016463, 3970, -225191206),
        (115982574202, 115982574201, 3972, 0),
        (115532258122, 115532258121, 21590, 0),
    ]
    check(len(rows) == len(expected), "number of examples")
    print("\nSummary   Delta = dim Der(A) - n + 1")
    print(f"{'Construction':<21} {'n':>16} {'dim Der(A)':>16} {'e':>6} {'Delta':>13}")
    print("-" * 76)
    for row, target in zip(rows, expected):
        actual = (row.n, row.d, row.e, row.delta)
        check(actual == target, f"{row.name}: expected {target}, computed {actual}")
        print(f"{row.name:<21} {row.n:16,d} {row.d:16,d} {row.e:6,d} {row.delta:13,d}")
    print("\nAll finite checks passed for the five counterexamples and two equality cases.")


def main():
    print("Jets, differential constants and vector fields on fat points")
    print("Exact arithmetic checks. The algebraic proofs are given in the paper.")
    print("\n[1/4] Full lattice and jet counts", flush=True)
    full, small = full_lattice()
    print("\n[2/4] Deleted lattice, dualizing module and bounds", flush=True)
    uniform, weighted, parent_length = deleted_lattice()
    print("\n[3/4] Gorenstein compression and its two finite certificates", flush=True)
    compressed = compression(parent_length, small)
    print("\n[4/4] Binary matrices, jet counts and connected sums", flush=True)
    matrix, single, repeated = matrix_examples()
    summary([full, uniform, weighted, compressed, matrix, single, repeated])


if __name__ == "__main__":
    main()
