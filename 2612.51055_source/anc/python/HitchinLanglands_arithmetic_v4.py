"""Independent arithmetic checks for Sections 2, 5, 9, 12 and 13.

No external dependencies. Run without -O. Uses gcd recursion on partitions,
direct slope tests on flags, and volume integration at the self-dual wall.
These computations do not establish any sheaf-theoretic comparison.
"""
from math import gcd, comb
from itertools import product
from HitchinLanglands_check_v4 import volume, reflected


def gcd_tests(stop):
    count = twisted = 0
    for n in range(2, stop+1):
        dims = [comb(n,i) for i in range(n)]
        # Separate one part from a partition. Its complement is arbitrary.
        g = [1]
        for R in range(1, n):
            g.append(gcd(*(dims[i]*g[R-i] for i in range(1,R+1))))
        for R, val in enumerate(g):
            assert val == n//gcd(n,R)
            count += 1
        for k in range(1,n+1):
            if n % k:
                continue
            for e in range(1,k+1):
                if k % e:
                    continue
                for j in range(0,n,k):
                    m = n//e
                    D = g[j]
                    assert m//gcd(m,j) == D//gcd(D,e)
                    assert n//k % D == 0
                    if gcd(k,n//k) == 1 or n == 2:
                        assert D//gcd(D,e) == D
                    twisted += 1
    print(f"Gcd recursion passed for {count} rank-residue pairs in ranks 2..{stop}.")
    print(f"Divisor comparisons passed for {twisted} tuples (n,k,e,j).")


def rank_three(stop):
    checks = 0
    for g in range(2,stop+1):
        p = g-1
        for d in (-2,-1,0,1,2):
            flags = set()
            for a,b in product(range(3*p), repeat=2):
                bottom3 = d-6*p+a+2*b
                if bottom3 % 3:
                    continue
                bottom = bottom3//3
                middle = bottom+2*p-b
                top = middle+2*p-a
                assert top+middle+bottom == d
                ok = 3*bottom < d and 3*(bottom+middle) < 2*d
                assert ok == (max(2*a+b,a+2*b) < 6*p)
                if ok:
                    flags.add((a,b))
            raw = [rho for rho in range(1,6*p) if (rho+d)%3 == 0]
            oriented = [min(r,6*p-r) for r in raw]
            if d % 3:
                assert 1+len(flags)+len(oriented) == g*(2*g-1)
                assert len(set(oriented)) == len(raw) == 2*p
                assert sum(nu>p for nu in oriented) == p+p//3
            else:
                assert oriented.count(3*p)==1 and len(raw)==2*p-1
            if (g,d)==(2,1):
                assert flags == {(0,1),(2,0),(1,2)}
                assert raw == [2,5] and oriented == [2,1]
                assert [reflected(3,g,nu) for nu in oriented] == [126,243]
            checks += 1
    print(f"Rank-three slope and label checks passed in {checks} genus-degree cases.")


def endpoints():
    count = 0
    for n in range(3,11):
        for g in range(2,10):
            p = g-1
            nu = n*p
            a = reflected(n,g,nu)
            assert a == volume(n,g,nu)
            # At the fixed point of duality the two binomial tails coincide.
            m = n-1
            T = 2*m*p-1
            assert a == 2*n**g*sum(comb(T,i)*m**(m*p-1-i) for i in range(m*p))
            for label in (-n,-1,0,p,p+1,nu):
                assert reflected(n,g,label) == reflected(n,g,2*n*p-label)
            count += 1
    print(f"Self-dual volume tests passed for {count} pairs (n,g).")
    print("Duality checks passed at, below, and above the wall.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions execute.")
    gcd_tests(256)
    rank_three(51)
    endpoints()
