# Theorem 9.6: reduced denominator of P(Y) = sum_{a>=1} q^{-Na} C_a Y^a, checked via Berlekamp-Massey over Q.
from fractions import Fraction as Fr
from math import gcd
import sympy as sp
def coeff(n, g, k, q, a):
    m, p = n - 1, g - 1
    T = 2 * m * p - 1
    r, s = T - k, k - 1
    t = Fr(1, q)
    b = -(-a // n); h = -(-a // 2)
    val = t ** (T * h)
    for j in (r, s):
        val += (1 - t ** j) * sum(t ** (j * i + (T - j) * (a - i)) for i in range(b, h))
    return t ** (g * b) * val
def berlekamp_massey(seq):
    C = [Fr(1)]; B = [Fr(1)]; L = 0; mshift = 1; bb = Fr(1)
    for i in range(len(seq)):
        d = seq[i] + sum(C[j] * seq[i - j] for j in range(1, L + 1))
        if d == 0:
            mshift += 1
        elif 2 * L <= i:
            Tm = C[:]
            coef = d / bb
            C = C + [Fr(0)] * (len(B) + mshift - len(C))
            for j in range(len(B)): C[j + mshift] -= coef * B[j]
            L = i + 1 - L; B = Tm; bb = d; mshift = 1
        else:
            coef = d / bb
            C = C + [Fr(0)] * (len(B) + mshift - len(C))
            for j in range(len(B)): C[j + mshift] -= coef * B[j]
            mshift += 1
    return C[:L + 1]
Y = sp.symbols('Y')
bad = 0; tested = 0
for (n, g) in [(3, 2), (3, 3), (4, 2), (5, 2), (6, 2), (4, 3)]:
    m, p = n - 1, g - 1
    T = 2 * m * p - 1; N = T + g
    for k in range(1, m * p + 1):
        r, s = T - k, k - 1
        for q in (2, 3, 5):
            Lc = n * 2 // gcd(n, 2)
            lam_star = Fr(T, 2) + Fr(g, n)
            den = 1 - sp.Rational(1, q) ** (Lc * lam_star) * Y ** Lc     # exponent is an integer
            for j in sorted({r, s}):
                if j > 0:
                    lam_j = Fr(N + (n - 2) * (T - j), n); dj = g + 2 * j - T
                    Lj = 1 if dj == 0 else n
                    den *= 1 - sp.Rational(1, q) ** (Lj * lam_j) * Y ** Lj
            den = sp.Poly(sp.expand(den), Y)
            M = 2 * den.degree() + 12
            seq = [coeff(n, g, k, q, a) for a in range(1, M + 1)]
            C = berlekamp_massey(seq)
            got = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * Y ** i for i, c in enumerate(C)), Y)
            tested += 1
            if sp.expand(got.as_expr() - den.as_expr()) != 0:
                bad += 1
                if bad <= 5: print("  mismatch", (n, g, k, q), "deg claimed", den.degree(), "deg found", got.degree())
print("Theorem 9.6 reduced denominator (9.5) vs minimal recurrence: cases", tested, "failures", bad)
