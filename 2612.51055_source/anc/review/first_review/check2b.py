from fractions import Fraction as Fr
from math import comb, gcd, factorial
from functools import reduce
import sympy as sp

def vp(x, p):
    x = Fr(x)
    if x == 0: return 10**9
    a,b,v = x.numerator, x.denominator, 0
    while a % p == 0: a//=p; v+=1
    while b % p == 0: b//=p; v-=1
    return v
def D(r, t):
    val = Fr(sum(int(sp.mobius(e)) * comb((t + 1) * r // e, r // e) for e in sp.divisors(r)), (t + 1) * r * r)
    assert val.denominator == 1
    return int(val)
def mul(a, b, J):
    c = [0]*(J+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j > J: break
                c[i+j] += x*y
    return c
def series_counts(q, t, J):
    prod = [1] + [0]*J
    for v in range(1, J+1):
        e = D(v*q, t)
        fac = [0]*(J+1)
        for i in range(0, J//v + 1):
            fac[i*v] = (-1)**i * comb(e, i)
        prod = mul(prod, fac, J)
    A = [-prod[j] for j in range(1, J+1)]
    inv = [1] + [0]*J            # reciprocal
    for n in range(1, J+1):
        inv[n] = -sum(prod[i]*inv[n-i] for i in range(1, n+1))
    return A, inv[1:]
A, W = series_counts(4, 2, 4)
print("genus 2, q=4, rank 16: strict", A[3], "weak", W[3], "(claimed 2899873824, 2972513773)")
print("D_10 at t=2:", D(10, 2), "(claimed 100140);  W2-A2 = D10^2 even:", (series_counts(10,2,2)[1][1]-series_counts(10,2,2)[0][1]) == D(10,2)**2)
print("rank 3: 3∤d -> p(2p+1):", all(D(3, 2*p) == p*(2*p+1) for p in range(1, 9)), "; 3|d -> 2p^2:", all(series_counts(1, 2*p, 3)[0][2] == 2*p*p for p in range(1, 9)))

# Theorem 14.5 / (14.11) spot checks, genus two (t=2,h=3)
def e_a(l, a, t):
    rho = vp(12, l); lam = Fr(t*(t+1)) * Fr(l)**(a - rho)
    return vp(lam, l)
bad = 0; tested = 0
for l, amax in [(2, 4), (3, 3)]:
    for a in range(1, amax+1):
        q = l**a; ea = e_a(l, a, 2)
        J = 2 * l**ea
        if J * q > 200: continue
        A, W = series_counts(q, 2, J)
        for b in range(0, ea+1):
            j = l**b
            tested += 1
            if vp(A[j-1], l) != ea - b or vp(W[j-1], l) != ea - b: bad += 1
            j2 = 2*l**b
            if vp(W[j2-1]-A[j2-1], l) != 2*(ea-b): bad += 1
        # first discrepancy mod l at j = 2 l^ea
        first = next(j for j in range(1, J+1) if (W[j-1]-A[j-1]) % l)
        if first != 2*l**ea: bad += 1
        print("  l=%d a=%d q=%d e_a=%d first j with W_j != A_j mod l: %d (rank %d)" % (l, a, q, ea, first, first*q))
print("(14.11) spot checks: tested", tested, "failures", bad)

# F_{n,d}(L)
def c_e(e, d):
    return sum(u * int(sp.mobius(e // u)) for u in sp.divisors(e) if d % u == 0)
def Fnd(n, d, L):
    return Fr(sum(c_e(e, d) * comb((n + L) // e, n // e) for e in sp.divisors(gcd(n, L))), n + L)
def brute_F(n, d, L):
    cnt = 0
    def rec(i, left, wsum):
        nonlocal cnt
        if i == n:
            if wsum % n == d % n: cnt += 1
            return
        for b in range(left + 1):
            rec(i + 1, left - b, wsum + i * b)
    rec(1, L, 0)
    return cnt
bad = sum(1 for n in range(2, 8) for L in range(0, 8) for d in range(n) if Fnd(n, d, L) != brute_F(n, d, L))
print("F_{n,d}(L) formula vs brute force: failures", bad, "; F_{3,1}(0..3) =", [int(Fnd(3, 1, L)) for L in range(4)])
bad = sum(1 for n in range(2, 9) for L in range(2, 9) for d in range(max(n,L)) if Fnd(n, d, L) != Fnd(L, d, n))
print("Fredman reciprocity F_{n,d}(L)=F_{L,d}(n): failures", bad)

# Theorem 14.2 at u = 1
def tuples_sum(L, n, R, cap=None):
    if cap is None: cap = n
    if L == 0:
        if R == 0: yield ()
        return
    for i in range(min(cap, R), -1, -1):
        if R - i <= (L - 1) * i:
            for rest in tuples_sum(L - 1, n, R - i, i):
                yield (i,) + rest
bad = 0; tested = 0
for n in range(2, 13):
    for L in range(1, 5):
        for R in range(0, n * L + 1):
            gg = 0
            for tup in tuples_sum(L, n, R):
                gg = gcd(gg, reduce(lambda x, y: x * y, (comb(n, i) for i in tup), 1))
            tested += 1
            for l in sp.primerange(2, 50):
                pred = sum(1 for a in range(1, 12) if (R % l ** a) > L * (n % l ** a))
                if vp(gg, l) != pred: bad += 1
print("Theorem 14.2 at u=1 (l-adic valuations of gcd of binomial products): cases", tested, "failures", bad)
def partitions(nn, maxpart=None):
    if maxpart is None: maxpart = nn
    if nn == 0:
        yield []; return
    for a in range(min(nn, maxpart), 0, -1):
        for rest in partitions(nn - a, a): yield [a] + rest
res = []
for L in range(1, 8):
    gg = 0
    for lam in partitions(7):
        if len(lam) <= L: gg = gcd(gg, reduce(lambda x, y: x * y, (comb(9, i) for i in lam), 1))
    res.append(gg)
print("n=9,R=7 gcd with at most L parts, L=1..7:", res, "(claimed 36,36,18,18,18,18,9)")
x = sp.symbols('x')
print("disc(1+x(x-1)(x-2)(x-3)(x-4)) =", sp.discriminant(1 + x*(x-1)*(x-2)*(x-3)*(x-4), x), "(claimed 38569)")
