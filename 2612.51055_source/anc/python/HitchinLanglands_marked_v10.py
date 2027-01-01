"""Combinatorics of marked spectral fibres.

Enumerate all possible orbit partitions, rather than just two-block
partitions. This tests the derived sharp degree minima and the change of
index formula at the combinatorial level. It presumes the geometric
description of the Galois action proved in the manuscript.
"""
from math import comb, factorial, prod, gcd
from itertools import combinations_with_replacement


def partitions(n, k=1):
    if n == 0:
        yield ()
    for i in range(k, n+1):
        for rest in partitions(n-i, i):
            yield (i,) + rest


def val(m, ell):
    assert m > 0
    e = 0
    while m % ell == 0:
        m //= ell
        e += 1
    return e


def test_marked():
    checks = cases = degrees = 0
    for n in range(2, 25):
        f = factorial(n)
        orbits = [(gcd(*p), f//prod(factorial(j) for j in p))
                  for p in partitions(n)]
        primes = [l for l in range(2, n+2)
                  if all(l % a for a in range(2, l))]
        for s in range(1, 4 if n <= 10 else 2):
            costs = [(gcd(*(h for h, _ in multi)), prod(k for _, k in multi))
                     for multi in combinations_with_replacement(orbits, s)]
            cases += len(costs)
            for d in range(1, n):
                q = n // gcd(n, d)
                split = [k for h, k in costs if d % h == 0]
                assert gcd(*split) == q and min(split) == n
                for l in primes:
                    k0 = l**min(val(n, l), val(d, l))
                    got = min(b for b in split if val(b, l) == val(q, l))
                    assert got == comb(n, k0)
                    checks += 1
                best = {}
                for h, cost in costs:
                    r = h // gcd(h, d)
                    best[r] = min(best.get(r, cost), cost)
                assert best[q] == 1
                assert set(best) == {r for r in range(1, q+1) if q % r == 0}
                for r, cost in best.items():
                    if r < q:
                        t = prod(l**(val(d, l)+val(r, l))
                                 for l in primes if r % l == 0)
                        assert cost == comb(n, t)
                        degrees += 1
    print('Marked orbit partition families:', cases)
    print('Optimal prime valuation minima:', checks)
    print('Exact intermediate index minima:', degrees)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without optimisation.')
    test_marked()
