# Independent symbolic test of Lemma 7.1 (frame-change congruences) for n = 3,4,5.
import sympy as sp, random
random.seed(7)
eps = sp.symbols('eps')
def test(n, trials=3):
    m = n - 1
    Ps, Qs, Zs = sp.symbols('P Q Z')
    gs = sp.symbols('g0:%d' % (m - 1)) if m > 1 else ()
    P, Q, Z = eps * Ps, eps * Qs, eps * Zs
    ok = True
    for _ in range(trials):
        # Psi in basis e_0..e_{m-1}, w   (H = 0):  Psi e_{m-1} = -sum_{i<m} Z^{m-i} e_i + P w,  Psi w = Z w + Q e_0
        Psi = sp.zeros(n, n)
        for i in range(m - 1):
            Psi[i + 1, i] = 1
        for i in range(m):
            Psi[i, m - 1] = -Z ** (m - i)
        Psi[m, m - 1] = P
        Psi[m, m] = Z
        Psi[0, m] = Q
        rnd = lambda: sp.Rational(random.randint(1, 9), random.randint(1, 5))
        f = [rnd() for _ in range(m)]; rho = rnd(); delta = rnd(); gtop = rnd()
        v = sp.Matrix([0] * n)
        for i in range(m): v[i] = f[i]
        v[m] = rho
        wraw = sp.Matrix([0] * n)
        for i in range(m - 1): wraw[i] = eps * gs[i]
        wraw[m - 1] = gtop
        wraw[m] = delta
        cols = [v]
        for i in range(1, m): cols.append(Psi * cols[-1])
        B = sp.Matrix.hstack(*cols, wraw)
        Binv = B.inv()
        Psi2 = (Binv * Psi * B)
        ser = lambda e: sp.series(sp.together(e), eps, 0, m).removeO()
        Zp = ser(Psi2[m, m]); Pp = ser(Psi2[m, m - 1])
        c = [ser(Psi2[i, m]) for i in range(m)]
        # normalise w':  Q' = sum_i Z'^i c_i
        Qp = ser(sum(Zp ** i * c[i] for i in range(m)))
        r1 = sp.expand(Pp.subs(Ps, 0)); r2 = sp.expand(Qp.subs(Qs, 0)); r3 = sp.expand((Zp - Z).subs({Ps: 0, Qs: 0}))
        lin = lambda e, s: sp.expand(e).coeff(eps, 1).coeff(s, 1)
        okk = (r1 == 0 and r2 == 0 and r3 == 0)
        # linear transition: P' = (f/d) P, Q' = (d/f) Q, Z'-Z = (gamma/d) P - (rho/f) Q
        l1 = sp.simplify(lin(Pp, Ps) - f[0] / delta) == 0 and sp.simplify(lin(Qp, Qs) - delta / f[0]) == 0
        l2 = sp.simplify(lin(Zp, Ps) - gtop / delta) == 0 and sp.simplify(lin(Zp, Qs) + rho / f[0]) == 0
        ok = ok and okk and l1 and l2
    return ok
for n in (3, 4, 5):
    print("n =", n, ": P' in (P)+b^m, Q' in (Q)+b^m, Z'-Z in (P,Q)+b^m, and linear parts as stated:", test(n))
