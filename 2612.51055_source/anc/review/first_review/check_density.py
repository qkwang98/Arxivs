# Proposition 9.11 (squarefree P_h) and Corollary 9.10 (exact density of eps_l(g) >= r), small cases.
from fractions import Fraction as Fr
from math import comb, factorial
import sympy as sp
X = sp.symbols('X')
def Ppoly(h, n):
    m = n - 1; lam = sp.Rational(n * n, m)
    return sp.expand(sum(lam ** a * sp.ff(X - 2 * a, h - a) / factorial(h - a) for a in range(h + 1)))
bad = 0; tested = 0
for n in range(3, 13):
    for h in range(1, 13):
        P = sp.Poly(Ppoly(h, n), X)
        tested += 1
        if sp.gcd(P, P.diff(X)).degree() != 0: bad += 1
print("Proposition 9.11 (P_h squarefree), n<=12, h<=12: cases", tested, "failures", bad)

def vl(x, l):
    x = Fr(x)
    if x == 0: return 10 ** 6
    a, b, v = x.numerator, x.denominator, 0
    while a % l == 0: a //= l; v += 1
    while b % l == 0: b //= l; v -= 1
    return v
bad = 0; tested = 0
for n in (3, 4, 5, 6, 8, 9, 10):
    m = n - 1
    for l in sp.primefactors(n):
        e = vl(n, l); c = vl(2, l)
        for h in range(1, 7):
            B = 2 * e + vl(h, l)
            if not h < l ** B: continue
            P = sp.Poly(Ppoly(h, n), X)
            coeffs = [Fr(int(sp.numer(cf)), int(sp.denom(cf))) for cf in P.all_coeffs()]
            def Pval(x):
                r = Fr(0)
                for cf in coeffs: r = r * x + cf
                return r
            for r in (B, B + 1):
                # condition depends on p modulo l^R for R comfortably large
                R = r + 4
                if l ** R > 300000: continue
                cnt = sum(1 for p in range(l ** R) if vl(Pval(2 * m * p - 2), l) >= r)
                emp = Fr(cnt, l ** R)
                pred = sum(Fr(l) ** (c - r - vl(h * comb(h - 1, j), l)) for j in range(h) if j % (l ** c) == 0)
                tested += 1
                if emp != pred:
                    bad += 1
                    if bad <= 6: print("  mismatch n,l,h,r:", n, l, h, r, "empirical", emp, "predicted", pred)
print("Corollary 9.10 density of v_l(P_h(X)) >= r over a full period: cases", tested, "failures", bad)
