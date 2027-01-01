"""Check facet degrees via lattice counts and Ehrhart finite differences.

Uses Python 3.10 or later, standard library only. Run with assertions on.
This tests the numerical cycle counts and their sum. The identification
with the monodromy of the analytic germ is established by the proof.
"""
from math import comb, lcm
from functools import lru_cache


def monomials(d, degree):
    return comb(d + degree - 1, degree)


@lru_cache(None)
def central_count(n, g, r, s, a):
    # Degree l in c,u,v, with both block degrees bounded by l/2.
    # The exponent of c is then forced, while z has degree n(a-l/2).
    return sum(comb(r + l//2, r) * comb(s + l//2, s)
               * monomials(g, n*a - n*l//2)
               for l in range(2*a+1) if n*l % 2 == 0)


@lru_cache(None)
def block_count(n, g, T, j, a):
    # x is the total in the distinguished block of size j and y the
    # total in the other T-j coordinates. The z-degree is determined.
    return sum(monomials(j, x)*monomials(T-j, y)
               * monomials(g, n*a - x - (n-1)*y)
               for y in range(a+1)
               for x in range(y, n*a - (n-1)*y + 1))


def volume(count, dimension):
    row = [count(a) for a in range(dimension + 2)]
    for _ in range(dimension):
        row = [b-a for a, b in zip(row, row[1:])]
    assert row[0] == row[1] > 0
    return row[0]


def check(n, g, k):
    T = 2*(n-1)*(g-1) - 1
    N = T + g
    r, s = T-k, k-1
    L = lcm(2,n)
    A = volume(lambda a: central_count(n,g,r,s,a), N-1)
    assert L*A == 2*n**g * comb(T-1,s)
    B = []
    for j in (r, s):
        if not j:
            continue
        b = volume(lambda a: block_count(n,g,T,j,a), N-1)
        assert b == n**g * sum(comb(T-1,i)*(n-1)**(j-1-i)
                               for i in range(j))
        B.append(b)
    degree = n**g * sum(comb(T,i)*(n-1)**max(i-k,k-1-i)
                         for i in range(T+1))
    assert L*A + n*sum(B) == degree
    if n == 3 and g == 2:
        print(f'Rank 3 genus 2 k={k}: {A} cycles of length {L}, '
              f'{sum(B)} of length {n}, degree {degree}.')
    return len(B) + 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    counts = []
    for n in range(3,8):
        for g in range(2,5):
            for k in range(1,(n-1)*(g-1)+1):
                counts.append(check(n,g,k))
    print(f'Facet degrees with repetition checked: {sum(counts)}')
    print(f'Total sheet counts checked: {len(counts)}')
