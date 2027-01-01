"""Independent finite checks of Sections 9 and 14, Python 3.9+.
Run with no -O. Keep HitchinLanglands_check_v4.py alongside.
The finite checks are distinct from the general proofs in the manuscript.
"""
from functools import lru_cache
from math import comb, gcd, prod
from itertools import combinations
from HitchinLanglands_check_v4 import reflected


@lru_cache(None)
def divs(n):
    return [d for d in range(1, n+1) if n % d == 0]


@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divs(n) if d < n)


def ram(h, d):
    return sum(i*mu(h//i) for i in divs(gcd(h, d)))


def exact(a, b):
    z, r = divmod(a, b)
    assert r == 0
    return z


def centre(n, g):
    m, H = n-1, (n-1)*(g-1)
    T = 2*H-1
    row = sorted((comb(T, j) for j in range(T+1)), reverse=True)
    # Fill successive centred strips, then run (9.3) in reverse.
    tail, f = 2**T, 2**T
    for r in range(1, H):
        tail -= sum(row[2*r-2:2*r])
        f += (m-1)*m**(r-1)*tail
    seq = {H: f}
    seq[H-1] = exact((m*m+1)*f+(m-1)*comb(T+1, H), 2*m)
    for k in range(H-1, -1, -1):
        seq[k-1] = exact((m*m+1)*seq[k]+(m-1)*comb(T+1, k), m)-seq[k+1]
    for k, val in seq.items():
        assert val*n**g == reflected(n, g, g-1+k)
        if k < H:
            assert val > seq[k+1]
    return len(seq)


def subset_count(n, d, t):
    # Chern with u=t+1, v=t even.
    assert t % 2 == 0
    b = (t+1)*n
    return exact(sum(ram(h,d)*comb(b//h, n//h) for h in divs(n)), b)


def primitive(n, p):
    return exact(subset_count(n,1,2*p), n)


def strict_euler(n, d, p):
    j = gcd(n,d)
    q = n//j
    coeffs = [1]+[0]*j
    for v in range(1, j+1):
        b = primitive(v*q, p)
        coeffs = [sum(coeffs[r-i*v]*(-1)**i*comb(b,i)
                      for i in range(min(b,r//v)+1)) for r in range(j+1)]
    return -coeffs[j]


def direct(n, d, p, weak=False):
    # Source-to-target enumeration. At position i there are n-i
    # degrees remaining. A candidate e forces their sum to be at
    # least (n-i)*e-2*p*binom(n-i,2). No cyclic closure is imposed.
    @lru_cache(None)
    def count(i, previous, total):
        if i == n:
            return int(total == d)
        low = d-total if i == n-1 else ((i+1)*d-int(weak))//n+1-total
        if i:
            low = max(low, previous-2*p)
        high = (d-total)//(n-i)+p*(n-i-1)
        return sum(count(i+1,e,total+e) for e in range(low,high+1))
    return count(0,0,0)


def labels():
    total = 0
    for p in range(1,4):
        for n in range(1,11):
            for d in range(n):
                s, q = d//gcd(n,d), n//gcd(n,d)
                # Weak labels from an ordered sequence of strict labels.
                weak = [1]
                for j in range(1,gcd(n,d)+1):
                    weak.append(sum(weak[j-u]*strict_euler(u*q,u*s,p)
                                    for u in range(1,j+1)))
                assert direct(n,d,p) == strict_euler(n,d,p)
                assert direct(n,d,p,True) == weak[-1]
                total += 1
    n6 = [direct(6,d,1) for d in range(6)]
    assert n6 == [121,171,168,161,168,171]
    print("Genus two, rank six, strict counts", n6)
    print("Strict and weak slope checks:",total,"rank-degree-genus cases.")
    raw = 0
    for t, max_n in [(2,7),(4,4)]:
        for n in range(1,max_n+1):
            r = [0]*n
            # Choosing the n-1 excluded integers is cheaper.
            b = (t+1)*n
            for rest in combinations(range(1,b), n-1):
                r[(b*(b-1)//2-sum(rest))%n] += 1
            assert r == [subset_count(n,d,t) for d in range(n)]
            raw += sum(r)
    print("Direct subset counts:",raw,"subsets.")


def digits(n, R, L, w):
    # One tuple must realise the minima for the entire chain of moduli.
    assert w[0] == 1 and w[-1] > max(n,R)
    delta = [int(R%h > L*(n%h)) for h in w]
    parts = [0]*L
    V = R
    for j in range(len(w)-2,-1,-1):
        p = exact(w[j+1],w[j])
        nd = n//w[j]%p
        lo,hi = (nd+1-delta[j],p-1) if delta[j+1] else (0,nd-delta[j])
        assert 0 <= lo <= hi < p
        x = min(V//w[j],hi+(L-1)*nd)
        V -= x*w[j]
        assert x >= lo
        for s in range(L):
            take = min(x,hi if s == 0 else nd)
            parts[s] += w[j]*take
            x -= take
        assert x == 0
    assert V == 0 and sum(parts) == R and max(parts) <= n
    assert [sum(i%h > n%h for i in parts) for h in w] == delta


@lru_cache(None)
def cycl(h, u):
    if h == 1:
        return u-1
    if u == 1:
        return exact(h, prod(cycl(d,u) for d in divs(h) if 1 < d < h))
    return exact(u**h-1,prod(cycl(d,u) for d in divs(h) if d < h))


@lru_cache(None)
def gaussian(n, i, u):
    if not i or n == i:
        return 1
    return gaussian(n-1,i-1,u)+u**i*gaussian(n-1,i,u)


def rectangles():
    chains = rects = 0
    for n in range(2,19):
        for L in range(1,6):
            for R in range(n*L+1):
                for ell in [2,3,5,7,11,13,17,19]:
                    for m in range(1,n+1):
                        if m%ell == 0:
                            continue
                        w = [1] if m == 1 else [1,m]
                        while w[-1] <= max(n,R):
                            w.append(w[-1]*ell)
                        digits(n,R,L,w)
                        chains += 1
        for u in (1,2,3,5,8):
            dp = [1]
            gs = [gaussian(n,i,u) for i in range(n+1)]
            for L in range(1,6):
                nxt = [0]*(len(dp)+n)
                for r,v in enumerate(dp):
                    for i,c in enumerate(gs):
                        nxt[r+i] = gcd(nxt[r+i], v*c)
                dp = nxt
                for R,v in enumerate(dp):
                    D = prod(cycl(h,u) for h in range(2,n+1) if R%h>L*(n%h))
                    assert v == D
                    rects += 1
    print("Mixed-radix simultaneous witnesses:",chains)
    print("Integer specialisations via independent Gaussian gcd recursion:",rects)
    assert [prod(cycl(h,1) for h in range(2,10) if 7%h>L*(9%h))
            for L in range(1,8)] == [36,36,18,18,18,18,9]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this script without -O.")
    print("Subregular checks from the middle outwards:",
          sum(centre(n,g) for n in range(3,13) for g in range(2,9)))
    labels()
    rectangles()
    print("All checks passed.")

