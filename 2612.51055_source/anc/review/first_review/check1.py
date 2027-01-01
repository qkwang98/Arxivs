"""Independent recomputation of numerical claims, batch 1 (Sections 1, 9, 10, 12)."""
from fractions import Fraction as Fr
from math import comb, gcd
from itertools import product
import sympy as sp


def M(n, g, nu):
    m, p = n - 1, g - 1
    k = nu - p
    T = 2 * m * p - 1
    s = Fr(0)
    for j in range(T + 1):
        s += comb(T, j) * Fr(m) ** max(j - k, k - 1 - j)
    return n ** g * s


print("== formula (1.3) values ==")
for (n, g, nu, want) in [(3, 2, 2, 126), (3, 2, 3, 90), (3, 2, 1, 243), (4, 2, 3, 1920), (3, 3, 3, 29538)]:
    print((n, g, nu), M(n, g, nu), "claimed", want, "OK" if M(n, g, nu) == want else "MISMATCH")

# duality symmetry nu <-> 2np - nu, integrality, k<=0 closed form, (1.4)
bad = 0
for n in range(3, 8):
    for g in range(2, 6):
        m, p = n - 1, g - 1
        N = (2 * n - 1) * p
        T = 2 * m * p - 1
        for nu in range(-5, 2 * n * p + 6):
            v = M(n, g, nu)
            if v.denominator != 1:
                bad += 1
            if v != M(n, g, 2 * n * p - nu):
                bad += 1
            k = nu - p
            if k <= 0 and v != Fr(m) ** (-k) * n ** N:
                bad += 1
            if k > 0 and nu <= n * p:
                diff = v - Fr(m) ** (-k) * n ** N
                rhs = n ** g * sum(comb(T, j) * (Fr(m) ** (k - 1 - j) - Fr(m) ** (j - k)) for j in range(k))
                if diff != rhs or diff <= 0:
                    bad += 1
print("symmetry / integrality / k<=0 closed form / (1.4): failures =", bad)

# recurrence (9.3) and strict convexity, unique minimum at k = H
bad = 0
for n in range(3, 8):
    for g in range(2, 6):
        m, p = n - 1, g - 1
        T = 2 * m * p - 1
        H = m * p
        f = lambda k: M(n, g, p + k) / n ** g
        for k in range(-3, 2 * H + 4):
            lhs = m * (f(k - 1) + f(k + 1)) - (m * m + 1) * f(k)
            rhs = (m - 1) * (comb(T + 1, k) if 0 <= k <= T + 1 else 0)
            if lhs != rhs:
                bad += 1
            if not (f(k - 1) - 2 * f(k) + f(k + 1) > 0):
                bad += 1
        vals = {k: f(k) for k in range(-3, 2 * H + 4)}
        mn = min(vals.values())
        if [k for k in vals if vals[k] == mn] != [H]:
            bad += 1
print("recurrence (9.3) / convexity / unique min: failures =", bad)

# Erdos formula (9.2)
def E(T, a):
    row = sorted((comb(T, j) for j in range(T + 1)), reverse=True)
    return sum(row[:a])
bad = 0
for n in range(3, 8):
    for g in range(2, 6):
        m, p = n - 1, g - 1
        T = 2 * m * p - 1
        H = m * p
        fH = M(n, g, p + H) / n ** g
        rhs = 2 ** T + (m - 1) * sum(m ** (r - 1) * (2 ** T - E(T, 2 * r)) for r in range(1, H))
        if fH != rhs:
            bad += 1
print("(9.2): failures =", bad)

print("\n== Hilbert series (1.6) ==")
t = sp.symbols('t')
def L(j):
    return sum(t ** i for i in range(j))
def HD(n, g):
    m, p = n - 1, g - 1
    N = (2 * n - 1) * p
    num = sp.expand(L(n) ** N + sum(t ** i for i in range(1, n - 1)) * L(n) ** g)
    q, r = sp.div(num, L(m), t)
    return sp.Poly(q, t), r
pq, r = HD(3, 2)
print("n=3,g=2 coefficients:", pq.all_coeffs()[::-1], "remainder", r)
print("claimed (12.3):      ", [1, 5, 12, 21, 26, 26, 19, 11, 4, 1])
for (n, g) in [(3, 2), (3, 3), (4, 2), (4, 3), (5, 2), (6, 2)]:
    pq, r = HD(n, g)
    co = pq.all_coeffs()
    print((n, g), "remainder", r, "min coeff", min(co), "value at 1", sum(co), "M(k=1)", M(n, g, g))

print("\n== lengths of R/J and R/J-bar ==")
def mons(nvars, deg):
    if nvars == 1:
        yield (deg,)
        return
    for a in range(deg + 1):
        for rest in mons(nvars - 1, deg - a):
            yield (a,) + rest

def in_Jpower(x, U, V, w, n, a):
    D = x + U + V + w
    l = x + U + V
    qmax = min(x + U, x + V, l // 2)
    q = min(a, qmax)
    return D - 2 * q >= n * (a - q)

def in_Jbar(x, U, V, w, n, a):
    D = x + U + V + w
    l = x + U + V
    return (D + (n - 2) * (x + U) >= n * a) and (D + (n - 2) * (x + V) >= n * a) and (2 * D + (n - 2) * l >= 2 * n * a)

def colength(n, r, s, g, a, test):
    tot = 0
    bound = n * a
    for x in range(bound + 1):
        for U in range(bound + 1 - x) if r > 0 else [0]:
            for V in range(bound + 1 - x - U) if s > 0 else [0]:
                for w in range(bound + 1 - x - U - V):
                    if not test(x, U, V, w, n, a):
                        mult = (comb(U + r - 1, r - 1) if r > 0 else 1) * (comb(V + s - 1, s - 1) if s > 0 else 1) * comb(w + g - 1, g - 1)
                        tot += mult
    return tot

print("(n,g,k)=(4,2,2): r=3,s=1: len R/J =", colength(4, 3, 1, 2, 1, in_Jpower), " len R/Jbar =", colength(4, 3, 1, 2, 1, in_Jbar), "(claimed 72, 69)")
print("(n,g,k)=(3,2,1): r=2,s=0: len R/J =", colength(3, 2, 0, 2, 1, in_Jpower), "(claimed 18)")

print("\n== Hilbert-Samuel multiplicity e(J) by exact interpolation ==")
def eJ(n, g, k, test):
    m, p = n - 1, g - 1
    T = 2 * m * p - 1
    N = T + g
    r, s = T - k, k - 1
    A = sp.symbols('A')
    # powers are polynomial only for large a; integral closures give an Ehrhart polynomial
    pts = [(a, colength(n, r, s, g, a, test)) for a in range(1, N + 2)]
    poly = sp.interpolate(pts, A)
    lead = sp.Poly(poly, A).coeff_monomial(A ** N)
    return lead * sp.factorial(N), N
for (n, g, k) in [(3, 2, 1), (3, 2, 2), (4, 2, 1), (4, 2, 2), (4, 2, 3)]:
    e, N = eJ(n, g, k, in_Jbar)
    print((n, g, k), "N =", N, " N!*leading coeff of len(R/closure(J^a)) =", e, "  formula M =", M(n, g, g - 1 + k))
