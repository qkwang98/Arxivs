"""Exact arithmetic checks for the multiplicity formulas, Python 3.9+.

Run with python HitchinLanglands_check_v4.py, without -O. Only the standard
library is required. These calculations test identities and examples in the
paper. They do not establish that the Hitchin equations reduce the comparison
ideal. The labels in the higher-rank tests are for the constant subregular
family and for a specified collection of full flags.

Throughout, p=g-1, m=n-1, T=2mp-1, N=T+g, k=nu-p. We use a for ideal
powers. A full flag is numbered in the direction of its nonzero arrows.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod


def blocks(count, degree):
    """Monomial count in a block, including an empty block."""
    return comb(count + degree - 1, degree) if count else int(degree == 0)


def reflected(n, g, nu):
    p, m = g-1, n-1
    T, k = 2*m*p-1, nu-p
    return n**g * sum(comb(T, j)*m**max(j-k, k-1-j) for j in range(T+1))


@lru_cache(maxsize=None)
def volume_cap(n, T, h):
    """Integrate the two powers by monomial expansion over Q.

    Integrand (without prefactor) is
    y^(T-h-1) ((n-(n-1)y)^h - (2-y)^h) on [0,1].
    """
    assert 0 <= h < T
    value = comb(T, h)*(T-h)*sum(
        Fraction(comb(h, j)*(n**(h-j)*(1-n)**j - 2**(h-j)*(-1)**j), T-h+j)
        for j in range(h+1))
    assert value.denominator == 1
    return value.numerator


def volume(n, g, nu):
    p, m = g-1, n-1
    T, k = 2*m*p-1, nu-p
    r, s = T-k, k-1
    assert r >= 0 and s >= 0
    return n**g * (2**T + volume_cap(n, T, r) + volume_cap(n, T, s))


def check_identities(n, g):
    """Use the oriented interval 0 < nu < np, including formal labels.

    Noncoprime values test polynomial and arithmetic identities only.
    """
    p, m = g-1, n-1
    N = (2*n-1)*p
    for nu in range(1, n*p):
        k = nu-p
        predicted = reflected(n, g, nu)
        if k <= 0:
            assert predicted == m**(-k)*n**N
        else:
            assert predicted == volume(n, g, nu)
            assert m**k*predicted > n**N
        assert predicted % n == 0
        assert predicted == reflected(n, g, 2*n*p-nu)


def multiply(left, right):
    """Univariate polynomial product in increasing order of degree."""
    result = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                result[i+j] += a*b
    return result


def geometric_power(n, exponent):
    """(1+t+...+t^(n-1))^exponent, by running sums."""
    result = [1]
    for _ in range(exponent):
        new = []
        total = 0
        for i in range(len(result)+n-1):
            if i < len(result):
                total += result[i]
            if i >= n:
                total -= result[i-n]
            new.append(total)
        result = new
    return result


def first_wall(n, g):
    """Compute the graded bound by the weighted rank-one determinantal ring.

    The two rows have weights 1 and n. Adjoin g degree-one variables and
    impose r+g+1 parameters of degree n. Then add the two shifted pieces.
    Compare the resulting polynomial with the quotient identity only at
    the end. For gcd(n,g)>1 this is a formal test of the algebraic identity.
    """
    p, m = g-1, n-1
    T = 2*m*p-1
    N, r = T+g, T-1
    top = m*N-(m-1)
    bound = top + n + 2
    series = [0]*(bound+1)
    for b in range(bound//n+1):
        for a in range(bound-n*b+1):
            series[a+n*b] += comb(r-1+a+b, a+b)
    # Divide by (1-t)^g by repeated cumulative summation.
    for _ in range(g):
        for i in range(1, bound+1):
            series[i] += series[i-1]
    # Multiply by the regular-sequence factor (1-t^n)^(r+g+1).
    for _ in range(r+g+1):
        for i in range(bound, n-1, -1):
            series[i] -= series[i-n]
    assert all(a >= 0 for a in series)
    low = geometric_power(n, g)
    for i, a in enumerate(low):
        series[i+1] += a
        series[i+n] += a
    assert series[top] == 1 and not any(series[top+1:])
    result = series[:top+1]
    numerator = geometric_power(n, N)
    for j in range(1, m):
        for i, a in enumerate(low):
            numerator[i+j] += a
    assert multiply(result, [1]*m) == numerator
    assert sum(result) == reflected(n, g, g) == (n**N+(n-2)*n**g)//m
    return result


def weighted(n, a, x, u, v, z):
    """Three valuation conditions for the integral closure of J^a."""
    l = x+u+v
    D = l+z
    return (D+(n-2)*(x+u) >= n*a and D+(n-2)*(x+v) >= n*a
            and 2*D+(n-2)*l >= 2*n*a)


def allocated(n, a, x, u, v, z):
    """Direct test for membership in J^a by trying every factor count."""
    D = x+u+v+z
    return any(D >= n*a-(n-2)*b and max(0, b-u)+max(0, b-v) <= x
               for b in range(a+1))


def check_weights():
    # Enumerate four-block degrees through total degree na in each test.
    for n in range(3, 10):
        for a in range(1, 5):
            for D in range(n*a+1):
                b = (n*a-D+n-3)//(n-2)
                for x in range(D+1):
                    for u in range(D-x+1):
                        for v in range(D-x-u+1):
                            z = D-x-u-v
                            can = allocated(n, a, x, u, v, z)
                            assert can == (x+min(u, v) >= b and x+u+v >= 2*b)
                            closed = weighted(n, a, x, u, v, z)
                            assert not can or closed
                            # Rational allocation becomes integral at this scale.
                            q = n-2
                            assert closed == allocated(n, q*a, q*x, q*u, q*v, q*z)
                            if n == 3:
                                assert closed == can
    # In rank four, c z_1^2 lies outside J but its square lies in J^2.
    assert not allocated(4, 1, 1, 0, 0, 2)
    assert weighted(4, 1, 1, 0, 0, 2)
    assert allocated(4, 2, 2, 0, 0, 4)


def colengths(n, g, nu, a):
    """Return colengths for both J^a and its integral closure.

    All degrees below 2a are outside and all degrees at least na are
    inside. Count the remaining monomials by the totals of the blocks.
    """
    T, k = 2*(n-1)*(g-1)-1, nu-(g-1)
    N, r, s = T+g, T-k, k-1
    assert r >= 0 and s >= 0
    ordinary = closed = comb(2*a+N-1, N)
    for D in range(2*a, n*a):
        b = (n*a-D+n-3)//(n-2)
        for x in range(D+1):
            for u in range(D-x+1) if r else (0,):
                for v in range(D-x-u+1) if s else (0,):
                    if x+min(u, v) >= b and x+u+v >= 2*b:
                        continue
                    z = D-x-u-v
                    count = blocks(r, u)*blocks(s, v)*blocks(g, z)
                    ordinary += count
                    if not weighted(n, a, x, u, v, z):
                        closed += count
    return ordinary, closed


def rank_three_direct(max_power=6):
    """Multiply the five-variable genus-two monomial ideal explicitly.

    This test is independent of both the block inequalities and volume.
    Represent a monomial by its sorted tuple of variable indices.
    """
    generators = [(0, 0), (0, 1), (0, 2)]
    generators += list(combinations_with_replacement(range(5), 3))
    old = {}
    result = [0]
    for a in range(1, max_power+1):
        new = {}
        for degree in range(2*a, 3*a):
            current = set()
            for factor in generators:
                rem = degree-len(factor)
                if rem >= 3*(a-1):
                    prev = combinations_with_replacement(range(5), rem)
                else:
                    prev = old.get(rem, ())
                current.update(tuple(sorted(factor+other)) for other in prev)
            new[degree] = current
        result.append(comb(3*a+4, 5)-sum(map(len, new.values())))
        old = new
    return result


def differences(seq, order):
    for _ in range(order):
        seq = [b-a for a, b in zip(seq, seq[1:])]
    return seq


def check_powers(n, g, nu, show=False):
    N = (2*n-1)*(g-1)
    rows = [colengths(n, g, nu, a) for a in range(N+3)]
    actual, integral = map(list, zip(*rows))
    if n == 3:
        assert actual == integral
    if (n, g) == (3, 2):
        assert actual[:7] == rank_three_direct()
    if (n, g) == (4, 2):
        assert actual[1] > integral[1]
    expected = reflected(n, g, nu)
    for sequence in (actual, integral):
        assert differences(sequence, N) == [expected]*3
    if show:
        print(f"n={n}, g={g}, nu={nu}, powers 0..{N+2}")
        print("  Ordinary colengths", actual)
        print("  Closure colengths ", integral)
        print(f"  Both order-{N} differences", differences(actual, N))


def partitions(total, largest=None):
    """Partitions in weakly decreasing order."""
    if total == 0:
        yield ()
        return
    for part in range(min(total, largest or total), 0, -1):
        for tail in partitions(total-part, part):
            yield (part,)+tail


def check_full_flags(n, R):
    """The partition family suffices for the upper bound on the gcd.

    A part j means one zero of arrow n-j. Construct the line degrees
    from scratch at d=R and p=1. Stability for larger p also follows,
    since each terminal-slope inequality is strictest at p=1.
    """
    # R=0 uses the empty partition with weight one.
    target = n//gcd(n, R)
    divisor = 0
    count = 0
    for parts in partitions(R):
        arrows = [0]*n
        for j in parts:
            arrows[n-j] += 1
        assert sum((n-i)*arrows[i] for i in range(1, n)) == R
        degrees = [n-1]
        for i in range(1, n):
            degrees.append(degrees[-1]+arrows[i]-2)
        assert sum(degrees) == R
        assert all(n*sum(degrees[-j:]) < j*R for j in range(1, n))
        length = prod(comb(n, i)**arrows[i] for i in range(1, n))
        assert length % target == 0
        divisor = gcd(divisor, length)
        count += 1
    assert divisor == target
    return count


def check_rank_three_labels(g, d):
    p = g-1
    flags = [(a, b) for a, b in product(range(3*p), repeat=2)
             if (2*a+b-d) % 3 == 0 and max(2*a+b, a+2*b) < 6*p]
    labels = [i for sign in (-1, 1) for i in range(1, 3*p)
              if (i+sign*d) % 3 == 0]
    assert len(labels) == len(set(labels)) == 2*p
    assert len(flags)+len(labels)+1 == g*(2*g-1)
    assert sum(i > p for i in labels) == p+p//3
    assert min(a+b for a, b in flags) == 1


def check_orientation(n, g, d):
    """Check the degrees of an oriented constant subregular flag.

    L_i=L_1 K^(i-1) for 1 <= i <= n-1. W accounts for the last line.
    For the dual orientation call with -d. These are numerical tests.
    """
    p, m = g-1, n-1
    labels = [nu for nu in range(1, n*p) if (nu+d) % n == 0]
    assert len(labels) == p
    for nu in labels:
        l1 = (nu+d)//n - m*p
        lines = [l1+2*p*i for i in range(m)]
        W = d-sum(lines)
        A = 2*p+W-lines[0]
        B = 2*p+lines[-1]-W
        assert B == nu and A+B == 2*n*p
        assert all(n*sum(lines[:j]) < j*d for j in range(1, n))
        assert all(n*(W+sum(lines[:j-1])) < j*d for j in range(2, n))
        # The incidence of destabilising lifted lines must have lower dimension.
        assert 2*(n*W-d) < n*(A-p)
    return labels


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions execute.")
    check_weights()
    print("Allocation and valuation checks passed for n=3..9, powers 1..4.")
    print("Rank four defect verified: c z_1^2 is outside J, its square is in J^2.")
    for n in range(3, 10):
        for g in range(2, 36 if n == 3 else 9):
            check_identities(n, g)
            first_wall(n, g)
            for R in range(1, n):
                if gcd(R, n) != 1:
                    continue
                if n == 3:
                    check_rank_three_labels(g, R)
                forward = check_orientation(n, g, R)
                dual = check_orientation(n, g, -R)
                assert set(forward).isdisjoint(dual)
                assert (g in forward+dual) == ((g+R) % n == 0 or (g-R) % n == 0)
    print("Volumes, binomial sums, first-wall series and oriented degrees agree.")
    print("Ranges: n=3, g=2..35 and n=4..9, g=2..8. Formal identities include noncoprime labels.")
    assert reflected(3, 3, 3) == (3**10+3**3)//2 == 29538
    assert 2**6*3**10 == 3779136
    assert sum(first_wall(3, 3)) == 29538
    print("Genus-three fixed determinant example: rank 3779136 and microstalk dimension 29538.")
    h = first_wall(3, 2)
    assert h == [1, 5, 12, 21, 26, 26, 19, 11, 4, 1]
    print("Rank three genus two graded dimensions", h)
    count = sum(check_full_flags(n, R) for n in range(2, 25) for R in range(n))
    print(f"Full-flag gcd equals n/gcd(n,R) for n=2..24 and all residues ({count} partitions).")
    for n, g, d, nu, reference in [(3, 2, 1, 2, 126), (4, 2, 1, 3, 1920),
                                     (4, 3, 1, 3, 89478528), (5, 2, 3, 2, 488300)]:
        assert gcd(n, d) == 1 and nu in check_orientation(n, g, d)
        assert reflected(n, g, nu) == reference
        print(f"n={n}, g={g}, d={d}, nu={nu}: multiplicity {reference}")
    for g in range(2, 5):
        for nu in range(g, 3*(g-1)):
            if nu % 3:
                check_powers(3, g, nu, show=(g == 2))
    check_powers(4, 2, 3, show=True)


if __name__ == "__main__":
    main()
