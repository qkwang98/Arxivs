# Theorem 14.2 and Corollary 14.4 (Ito's ideal identity): test "principal ideal in Z[u]" in small cases.
import sympy as sp
from math import gcd
from functools import reduce
from itertools import combinations
u = sp.symbols('u')
def gbin(n, i):
    num = sp.Integer(1); den = sp.Integer(1)
    for a in range(1, i + 1):
        num *= (1 - u ** (n - i + a)); den *= (1 - u ** a)
    return sp.Poly(sp.cancel(num / den), u, domain='ZZ')
def unit_ideal(polys):
    """True iff the polys generate the unit ideal of Z[u]; uses resultants of random integer combinations."""
    import random
    random.seed(1)
    polys = [p for p in polys if not p.is_zero]
    if any(p.degree() == 0 and abs(p.LC()) == 1 for p in polys):
        return True
    m = 0
    for p in polys:
        if p.degree() == 0:
            m = gcd(m, int(p.LC()))
    for _ in range(12):
        a = sum((random.randint(-3, 3) * p for p in polys), sp.Poly(0, u, domain='ZZ'))
        b = sum((random.randint(-3, 3) * p for p in polys), sp.Poly(0, u, domain='ZZ'))
        if a.degree() > 0 and b.degree() > 0:
            m = gcd(m, int(sp.resultant(a.as_expr(), b.as_expr(), u)))
        elif a.degree() == 0 and not a.is_zero:
            m = gcd(m, int(a.LC()))
        if m == 1:
            return True
    if m == 0:
        return None
    for p in sp.primefactors(m):
        g = sp.Poly(0, u, modulus=p)
        for q in polys:
            g = sp.gcd(g, sp.Poly(q.as_expr(), u, modulus=p))
        if g.degree() > 0:
            return False
    return True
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
for n in range(2, 10):
    G = {i: gbin(n, i) for i in range(n + 1)}
    for L in range(1, 4):
        for R in range(0, n * L + 1):
            gens = [reduce(lambda a, b: a * b, (G[i] for i in t), sp.Poly(1, u, domain='ZZ')) for t in tuples_sum(L, n, R)]
            D = sp.Poly(1, u, domain='ZZ')
            for h in range(2, n + 1):
                if (R % h) > L * (n % h):
                    D = D * sp.Poly(sp.cyclotomic_poly(h, u), u, domain='ZZ')
            quots = []
            okdiv = True
            for gpoly in gens:
                q, r = sp.div(gpoly, D)
                if not r.is_zero: okdiv = False
                quots.append(q)
            tested += 1
            res = unit_ideal(quots)
            if not okdiv or res is not True:
                bad += 1; print("  problem at", n, L, R, okdiv, res)
print("Theorem 14.2 (Gaussian binomial products generate (D_{n,R,L})): cases", tested, "failures", bad)

# Ito's identity: s_lambda(1,u,..,u^{n-1}), lambda |- R
def partitions(nn, maxpart=None):
    if maxpart is None: maxpart = nn
    if nn == 0:
        yield []; return
    for a in range(min(nn, maxpart), 0, -1):
        for rest in partitions(nn - a, a): yield [a] + rest
def schur_spec(lam, n):
    if len(lam) > n: return sp.Poly(0, u, domain='ZZ')
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    num = sp.Integer(1); den = sp.Integer(1); nl = sum(i * x for i, x in enumerate(lam))
    for i, row in enumerate(lam):
        for j in range(row):
            hook = row - j + conj[j] - i - 1
            num *= (1 - u ** (n + j - i)); den *= (1 - u ** hook)
    return sp.Poly(sp.cancel(u ** nl * num / den), u, domain='ZZ')
bad = 0; tested = 0
for n in range(2, 9):
    for R in range(1, 9):
        gens = [schur_spec(lam, n) for lam in partitions(R)]
        target = sp.Poly(sp.cancel((1 - u ** n) / (1 - u ** gcd(n, R))), u, domain='ZZ')
        quots = []; okdiv = True
        for gp in gens:
            q, r = sp.div(gp, target)
            if not r.is_zero: okdiv = False
            quots.append(q)
        tested += 1
        res = unit_ideal(quots)
        if not okdiv or res is not True:
            bad += 1; print("  problem at", n, R, okdiv, res)
print("Corollary 14.4 (Ito identity), n<=8, R<=8: cases", tested, "failures", bad)
