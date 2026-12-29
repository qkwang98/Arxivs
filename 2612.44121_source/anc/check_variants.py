#!/usr/bin/env python3
"""Finite certificates for the two deleted-lattice sections and the compression.
Python >=3.9 (standard library).  No floating point arithmetic.
Run without options for the rank certificates. Pass --enumerate to
add direct checks on every subspace, and --rational for the four
canonical-module blocks over Q instead of modulo 1009.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
import sys


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def grass(n, k):
    if not 0 <= k <= n:
        return 0
    return grass(n-1, k-1) + 2**k*grass(n-1, k) if n else 1


def span(seq):
    S = {0}
    for x in seq:
        S |= {u ^ x for u in S}
    return tuple(sorted(S))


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


def rank(rows, p):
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
    Basis in K_2 is b_W t^(2-dim W) minus its projection to the base.
    """
    top = 1 << m
    E = tuple(range(2*top))
    F = tuple(range(top))
    project = lambda x: x % top
    spaces = {span((x, y)) for x in E for y in E}
    def full(data):
        return span(map(project, data)) == F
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
    r = rank(rows, p)
    K3 = 2**m if m < 3 else 7
    check((len(cols), r) == [(1, 0), (8, 6), (45, 41), (168, 161)][m],
          "Euler presentation")
    check(len(cols)-r == K3, "Euler injection in degree 3")
    print("Block", m, "columns", len(cols), "rank", r, "quotient", K3)
    return K3


def gram(n, p):
    # The upper half is dual to the lower half.
    spectrum = []
    for k in range((n-1)//2+1):
        diff = 2**(n-k)-2**k
        spectrum = [z+diff for z in spectrum]+[diff]
        check(all(z % p for z in spectrum), "noninvertible Gram matrix")
    print("Gram", n, "central list", spectrum, "prime", p)


pairs = [(-2, -2), (-2, -1), (-2, 0), (-1, 1), (0, 1), (2, 2)]
marks = [1, 2, 4, 8, 16, 32, 64, 15, 51, 85, 106]
weights = [2]*6+[-2, -1, 1, 1, 1]


def examples():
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
    check(43946 + 8128 - 17530 - 2923 + 129 == 31750, "principal bound")
    hilb6 = [sum(grass(6,k) for k in range(i+1)) for i in range(7)]
    check(hilb6 == [1,64,715,2110,2761,2824,2825], "six-space filtration")
    check(sum(hilb6[:3])+sum(2825-x for x in hilb6[3:]) == 1560, "six-space bound")
    r = [canonical(i, None if "--rational" in sys.argv else 1009) for i in range(4)]
    check(sum(grass(6, i)*v for i, v in enumerate(r)) == sum(b[-3:]) == 12496,
          "K3 total")
    w, counts = [], []
    for j in range(5):
        w.append(2**(4-j)*sum((-1)**i*comb(6-j, i)*grass(6-j-i, 4-j-i)
                             for i in range(5-j)))
        counts.append(sum(sum(v) == 1 for selected in combinations(pairs, j)
                          for v in product(*selected)))
    z = sum(x*y for x, y in zip(w, counts))
    check((w, counts, z) == ([1936, 320, 52, 8, 1], [0, 2, 7, 26, 27], 1239),
          "graph zeros")
    d = max(x+y for x, y in zip(b, b[1:])) + 127*b[-1]-sum(b[-2:])
    check(d == 27624 and sum(b)+z == 27626, "length and derivations")
    print("Graph weights", w, "multiplicities", counts)
    print("Non-Gorenstein: n =", sum(b)+z, "Der =", d, "gap =", sum(b)+z-1-d)
    print("Uniform q: n =", sum(b)+b[2], "Der =", d, "gap =", sum(b)+b[2]-1-d)
    check(all(len(span(c)) == 16 for c in combinations(marks, 4)), "4-independence")
    counts = [sum(sum(c) == 2 for c in combinations(weights, i)) for i in (1, 2, 3)]
    a = [grass(6, 2)-10*31+comb(10, 2), 31-9, 1]
    z2 = sum(x*y for x, y in zip(counts, a))
    check(counts == [6, 3, 33] and z2 == 2415, "compressed zeros")
    upper = 126+comb(126, 2)+h[2]+h[3]+h[4]-h[2]
    check(upper == 31623 and sum(h)+z2-2 == 31625, "compressed dimensions")
    print("Compression before annihilator check: n =", sum(h)+z2-2, "Der <=", upper)
    if "--enumerate" in sys.argv:
        a1, a2 = [1]*128, [1]*128
        a1[0] -= 16+1009
        a2[0] -= 8+2002
        for i, (x, y) in enumerate(pairs):
            a1[1 << i] += 1009*x
            a1[64+(1 << i)] += 1009*y
        for u, v in zip(marks, weights):
            a2[u] += 1001*v
        totals = [0, 0, 0, 0]
        for k in range(8):
            for W in allspaces(7, k):
                totals[0] += 1
                totals[1] += 64 not in W
                totals[2] += 64 not in W and sum(a1[x] for x in W) == 0
                totals[3] += sum(a2[x] for x in W) == 0
        check(totals == [sum(h), sum(b), z, z2], "enumeration")
        print("Independent enumeration", totals)


def compression_certificate():
    """Independent check using centered variables and an auxiliary symmetric form.
    In characteristic 11, use the pointwise stabilizer
    of a fixed 3-space.  Entries f are indexed by (point, plane).
    """
    P = range(1, 128)
    p = 11
    inv = lambda a: pow(a, -1, p)

    @lru_cache(None)
    def normal(tup):
        # Linear map on the span, identity on 0,...,7.  Assign an unused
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
    r = rank(rows, p)
    check(len(labels) == r == 215, "compression certificate")
    print("Alternative centered jet matrix:", len(rows), "x", len(labels), "rank", r, "mod", p)



def annihilator_certificate():
    # Test the 128-dimensional, uneliminated linear part.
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
    # Two four-spaces; all larger subspaces are spanned by adding <=3 vectors.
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
    rr = rank(rows, p)
    check(rr == 127, "annihilator certificate")
    print("Annihilator rank", rr, "mod", p, "hence Der = 31623")



if __name__ == "__main__":
    examples()
    compression_certificate()
    annihilator_certificate()
    print("All checks passed.")

