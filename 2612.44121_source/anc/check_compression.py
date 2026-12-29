#!/usr/bin/env python3
"""Certificates in Appendix C, using Python 3.9+ and the standard library.

The four-jet calculation is done in the basis y_a - y_1. The check of
the annihilator uses two prime fields and recursive subspace enumeration.
Indices of binary vectors use bit 0 for e_1. All ranks are exact.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, isqrt


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def rank(rows, p):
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
    return min(label(prefix+(i,j)) for i,j in permutations((b,c,b^c),2))


@lru_cache(None)
def through(b):
    return tuple(j for j in range(1,128) if j < (j ^ b))


def jet_test():
    p = 11
    # Lists of length <=3 meet at most 3 new directions outside the
    # fixed three-space. Use 6 bits for representatives, all 7 for sums.
    small = range(1,64)
    h_vars = {flag(0,b,c) for b,c in combinations(small,2)}
    f_vars = {flag(a,b,c) for a in range(2,64)
              for b,c in combinations(small,2)}
    keys = sorted(h_vars | f_vars)
    index = dict(zip(keys, range(len(keys))))
    triples = {}
    for t in combinations_with_replacement(range(2,64),3):
        orbit = min(label(v) for v in permutations(t))
        triples.setdefault(orbit, t)
    require((len(f_vars),len(h_vars),len(triples))==(141,15,163), "orbit counts")
    inv3, inv6 = pow(3,-1,p), pow(6,-1,p)

    def add_h(row,a,b,coeff):
        if a == b:
            for j in through(a):
                row[index[flag(0,a,j)]] += coeff*inv3
        else:
            row[index[flag(0,a,b)]] += coeff

    def add_t(row,a,b,c,coeff):
        if b != c:
            row[index[flag(a,b,c)]] += coeff
            return
        for j in through(b):
            row[index[flag(a,b,j)]] += coeff*inv3
        add_h(row,a,b,-coeff*inv6)
        add_h(row,1,b,coeff*inv6)

    def equation(a,b,c):
        row = [0]*len(keys)
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            add_t(row,i,j,k,1)
            add_t(row,i,j,1,-1)
            add_t(row,i,1,k,-1)
            add_t(row,i,1,1,1)
        return row

    rows = [equation(*t) for t in triples.values()]
    r = rank(rows,p)
    require(len(keys) == r == 156, "four-jet test")
    print("Jet matrix:", len(rows), "x", len(keys), "rank", r, "mod", p)


def spaces(n,k):
    """Subspaces inside a hyperplane, then one nontrivial coset at a time."""
    if k == 0:
        yield (0,)
    elif n >= k:
        yield from spaces(n-1,k)
        for base in spaces(n-1,k-1):
            for v in range(2**(n-1),2**n):
                if all(v <= (v^u) for u in base):
                    yield base + tuple(v^u for u in base)


def annihilator_test():
    marks = [1,2,4,8,16,32,64,15,51,85,106]
    weights = [2]*6 + [-2,-1,1,1,1]
    q = [1]*128
    q[0] -= 8 + 2*1001
    for v,w in zip(marks,weights):
        q[v] += w*1001

    def alpha(T):
        return sum(q[v] for v in T)

    lattice = [T for k in range(8) for T in spaces(7,k)]
    Z = [T for T in lattice if alpha(T) == 0]
    require(len(lattice) == 29212 and len(Z) == 2415, "exceptional count")
    require(all(len(T)==8 and not (3 in T and 12 in T) for T in Z), "Q test")
    for p in (10007,65537):
        require(all(p%d for d in range(2,isqrt(p)+1)), "primality")
        rows = [[int(i in T) for i in range(128)] for T in Z]
        for x,y in ((37,81),(5,112)):
            row = [0]*128
            superspaces = [T for T in lattice if all(i in T for i in (3,12,x,y))]
            require(len(superspaces) == 16, "interval size")
            for T in superspaces:
                c = 8-len(T).bit_length()
                require(alpha(T)%p, "denominator")
                coeff = (-1)**c * 2**comb(c,2)*pow(alpha(T),-1,p)
                for i in T:
                    row[i] += coeff
            require(sum(a*b for a,b in zip(q,row)) % p == 0, "q relation")
            rows.append(row)
        r = rank(rows,p)
        require(len(rows) == 2417 and r == 127, "annihilator rank")
        print("Annihilator:", len(rows), "x 128, rank", r, "mod", p)
    print("Compression: n = 31625, d = 31623, shortfall = 1")


if __name__ == "__main__":
    jet_test()
    annihilator_test()
    print("All checks passed.")

