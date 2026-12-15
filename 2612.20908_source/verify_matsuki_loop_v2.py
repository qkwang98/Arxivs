"""Exact verification script for
"Matsuki duality for U(p,q) loop groups" (Appendix A, revised version).

All linear algebra is exact over Q(i): a complex rank is computed as half the
rank of the realified rational matrix, with python-flint (fmpq_mat).
Run:  python3 verify_matsuki_loop_v2.py      (needs sympy, python-flint)
"""
import itertools, random, collections
import sympy as sp
import flint

I = sp.I
# ----------------------------------------------------------------------------
# Gaussian rationals as pairs of Fractions-compatible sympy Rationals
# ----------------------------------------------------------------------------
def re_im(z):
    z = sp.expand(z)
    a, b = sp.re(z), sp.im(z)
    assert a.is_rational and b.is_rational, z
    return sp.Rational(a), sp.Rational(b)

def crank(rows, ncols):
    """Exact rank over C of a list of complex rows with Gaussian-rational entries."""
    if not rows:
        return 0
    real = []
    for r in rows:
        ab = [re_im(z) for z in r]
        real.append([a for a, b in ab] + [b for a, b in ab])     # v
        real.append([-b for a, b in ab] + [a for a, b in ab])    # i*v
    M = flint.fmpq_mat(len(real), 2 * ncols,
                       [flint.fmpq(int(x.p), int(x.q)) for row in real for x in row])
    r = M.rank()
    assert r % 2 == 0
    return r // 2

# ----------------------------------------------------------------------------
# Lattices.  A lattice is the O-span of n generators g in C[t]^n, each given as
# a dict {exponent: vector}.  We use only the following certified facts:
#   * Lambda is contained in t^lo O^n, lo = least exponent of a generator;
#   * Lambda contains t^N O^n, N = t-adic valuation of det(generator matrix).
# ----------------------------------------------------------------------------
t = sp.symbols('t')

def gen_matrix(gens, n):
    cols = []
    for g in gens:
        cols.append([sum(sp.expand(v[l]) * t**e for e, v in g.items()) for l in range(n)])
    return sp.Matrix(cols).T

def certified_bounds(gens, n):
    lo = min(e for g in gens for e in g)
    d = sp.expand(gen_matrix(gens, n).det())
    assert d != 0, "generators are not a basis"
    N = min(m[0] for m in sp.Poly(d, t).monoms())
    return lo, N

def window_rows(gens, n, lo, N, M):
    """Spanning set of Lambda cap (exponents in [lo, M]), for M >= N.
    Rows are truncations of t^k g at exponent M; this is correct because every
    discarded term has exponent > M >= N and so lies in t^N O^n, inside Lambda.
    The tail t^e C^n, N <= e <= M, is added explicitly."""
    assert M >= N
    E = list(range(lo, M + 1)); width = len(E) * n
    rows = []
    for g in gens:
        gmin = min(g)
        for k in range(0, M - gmin + 1):
            v = [0] * width
            for e, vec in g.items():
                ee = e + k
                if ee <= M:
                    for l in range(n):
                        v[(ee - lo) * n + l] += sp.expand(vec[l])
            rows.append(v)
    for e in range(max(N, lo), M + 1):
        for l in range(n):
            v = [0] * width; v[(e - lo) * n + l] = 1; rows.append(v)
    return rows, E

def h0(gens, n, G, j, bounds=None):
    """dim (Lambda cap t^j Lambda^perp) = h^0(E_Lambda(j)), exactly.
    x in Lambda lies in t^j Lambda^perp iff B(t^j z, x) = 0 for all z in Lambda,
    where B(x, y) = sum_e h(x_e, y_e) and h(x, y) = x^T G conj(y).
    Elements of t^j Lambda^perp have exponents <= N-1+j, so x runs over
    Lambda cap [lo, N-1+j]; we write x = c R and impose linear conditions on x."""
    lo, N = bounds or certified_bounds(gens, n)
    top = N - 1 + j
    if top < lo:
        return 0
    M = max(N, top)
    R, E = window_rows(gens, n, lo, N, M)
    # spanning set of truncations of Lambda at exponent N-1 (enough for B(t^j z, x))
    Z = [r[: (N - lo) * n] for r in R] if N > lo else []
    def L(x):
        out = []
        for e in E:                                   # x has no exponent above top
            if e > top:
                out += x[(e - lo) * n:(e - lo + 1) * n]
        for z in Z:                                   # conj(B(t^j z, x)) = sum conj(z_{e-j}) G x_e
            s = 0
            for e in E:
                if e > top: continue
                ez = e - j
                if lo <= ez <= N - 1:
                    zz = z[(ez - lo) * n:(ez - lo + 1) * n]
                    xx = x[(e - lo) * n:(e - lo + 1) * n]
                    s += sum(sp.conjugate(zz[a]) * G[a] * xx[a] for a in range(n))
            out.append(sp.expand(s))
        return out
    LR = [L(r) for r in R]
    ncols = len(LR[0]) if LR else 0
    return crank(R, len(E) * n) - crank(LR, ncols)

def splitting(gens, n, G):
    """Splitting type (a_k) of E_Lambda with a certified range of twists.
    h^0(E(j)) = sum_k (a_k + j + 1)^+.  It vanishes for j <= lo - N, and once
    h^0(E(j1)) = n*j1 (= chi(E(j1)), since deg E = -n) all a_k >= -j1-1."""
    lo, N = certified_bounds(gens, n)
    j0 = lo - N
    h = {j0 - 1: 0, j0: 0}
    j = j0
    while True:
        j += 1
        h[j] = h0(gens, n, G, j, (lo, N))
        if h[j] == n * j and h[j - 1] == n * (j - 1):
            j1 = j
            break
    a = []
    for d in range(j0, j1):
        cnt = h[d + 1] - 2 * h[d] + h[d - 1]
        assert cnt >= 0
        a += [-d - 1] * cnt
    assert len(a) == n and sum(a) == -n, (a, h)
    return h, sorted(a, reverse=True)

def mtype(a):
    return tuple(sorted([x + 1 for x in a if x + 1 > 0], reverse=True))

def vec(*xs):
    return [sp.expand(x) for x in xs]

def add(u, v, c=1):
    return [sp.expand(a + c * b) for a, b in zip(u, v)]

# ----------------------------------------------------------------------------
def run_tables():
    out = []
    # 1. tau, symbolic
    u = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2); J = sp.diag(1, -1)
    for m in [1, 2, 3]:
        y = u * sp.diag(1, t**m)
        out.append(('tau', m, sp.simplify(y.inv() * J * y * J), sp.simplify(y.inv() * J * y.subs(t, -t) * J)))
    # 2. bundles of Lambda_(m), U(1,1)
    G2 = [1, -1]; U = vec(1, 1); W = vec(1, -1)
    def prof(gens, n, G):
        h, a = splitting(gens, n, G)
        return [h.get(j, None) if j in h else h0(gens, n, G, j) for j in range(-1, 5)], a
    for m in range(4):
        h, a = prof([{0: U}, {m: W}], 2, G2); out.append(('bund', m, h, a, mtype(a)))
    # 3. raising family, eps in {3/10, -1/5, 0}
    for mu in range(4):
        for eps in [sp.Rational(3, 10), sp.Rational(-1, 5), 0]:
            g1 = {0: add(U, W, eps / 2)}
            for k in range(1, mu + 1):
                g1[k] = [eps * x for x in W]
            h, a = prof([g1, {mu + 1: W}], 2, G2); out.append(('rinc', mu, eps, h, a, mtype(a)))
    # 4. box-moving family, s in {7/10, 2i/5, 0}
    G4 = [1, 1, -1, -1]
    e1, e2, f1, f2 = [vec(*r) for r in sp.eye(4).tolist()]
    u1, w1, u2, w2 = add(e1, f1), add(e1, f1, -1), add(e2, f2), add(e2, f2, -1)
    for a_, b_ in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2)]:
        for s in [sp.Rational(7, 10), 2 * I / 5, 0]:
            g4 = {b_ - 1: w2}
            if s != 0:
                g4[a_] = [s * x for x in w1]
            gens = [{0: u1}, {0: u2}, {a_ + 1: w1}, g4]
            h, a = prof(gens, 4, G4)
            pred = [sum(max(0, x + j) for x in [a_, b_]) + sum(max(0, j - x) for x in [a_, b_]) for j in range(-1, 5)]
            out.append(('rtr', (a_, b_), s, h, pred, a, mtype(a)))
    # 5. Smith invariants of the K-side family (exact over C[[t]])
    N = 6
    for a_, b_ in [(3, 1), (4, 1), (4, 2)]:
        for s in [1, 0]:
            A = sp.Matrix([[t**(N - a_ + 1), s * t**(N - a_)], [0, t**(N - b_ - 1)]])
            v1 = min(min(m[0] for m in sp.Poly(e, t).monoms()) for e in A if e != 0)
            vdet = min(m[0] for m in sp.Poly(A.det(), t).monoms())
            out.append(('smith', (a_, b_), s, (v1, vdet - v1), (N - v1, N - (vdet - v1))))
    # 6. twisted / untwisted invariants of points of M(a,b,c), SU(2,3), k=3; exact K_c
    rnd = random.Random(3)
    p, q, k = 2, 3, 3; n = p + q; Jm = sp.diag(*([1] * p + [-1] * q))
    def rand_unitary(m):
        A = sp.Matrix(m, m, lambda i, j: 0)
        for i in range(m):
            for j in range(i, m):
                if i == j:
                    A[i, i] = I * sp.Rational(rnd.randint(-3, 3), rnd.randint(1, 3))
                else:
                    z = sp.Rational(rnd.randint(-3, 3), rnd.randint(1, 3)) + I * sp.Rational(rnd.randint(-3, 3), rnd.randint(1, 3))
                    A[i, j] = z; A[j, i] = -sp.conjugate(z)
        Um = (sp.eye(m) - A) * (sp.eye(m) + A).inv()          # Cayley transform: exactly unitary
        assert sp.simplify(Um.H * Um - sp.eye(m)) == sp.zeros(m)
        return sp.simplify(Um)
    def signature(H):
        H = sp.simplify((H + H.H) / 2)
        if H.shape[0] == 0: return (0, 0, 0)
        x = sp.symbols('x'); cp = sp.Poly(sp.expand(H.charpoly(x).as_expr()), x)
        coeffs = [sp.expand(c) for c in cp.all_coeffs()]
        assert all(sp.im(c) == 0 for c in coeffs)
        z = 0
        while coeffs and coeffs[-1] == 0:
            coeffs.pop(); z += 1
        def changes(cs):
            cs = [c for c in cs if c != 0]
            return sum(1 for a_, b_ in zip(cs, cs[1:]) if a_ * b_ < 0)
        pos = changes(coeffs)                                  # Descartes, exact for real-rooted polynomials
        neg = changes([c * (-1)**i for i, c in enumerate(reversed(coeffs))][::-1])
        return (pos, neg, z)
    for (a, b, c) in [(1, 1, 1), (0, 2, 1), (0, 1, 2), (1, 2, 0), (2, 1, 0), (0, 3, 0)]:
        Kc = sp.diag(rand_unitary(p), rand_unitary(q))
        E = sp.eye(n)
        cols = [E[:, i] for i in range(a)] + [E[:, p + j] for j in range(b)] + [E[:, a + i] + E[:, p + b + i] for i in range(c)]
        V = Kc * sp.Matrix.hstack(*cols)
        Vp = sp.Matrix.hstack(*((V.H * Jm).nullspace()))
        sV = signature(V.H * Jm * V); sP = signature(Vp.H * Jm * Vp)
        tw = (sV[0] + sP[1], sV[1] + sP[0], sV[2] + sP[2]); un = (sV[0] + sP[0], sV[1] + sP[1], sV[2] + sP[2])
        r = k - (sp.Matrix.vstack(V[p:, :])).rank(); s_ = k - (sp.Matrix.vstack(V[:p, :])).rank()
        out.append(('tw', (a, b, c), (r, s_), p - r + s_, tw, (a + q - b - c, b + p - a - c, 2 * c), un))
    for o in out:
        print(o)

# ----------------------------------------------------------------------------
def run_roots():
    s = sp.Rational(3, 2) + I / 2
    def check(p, q, planes, label, gfun):
        n = p + q; J = sp.diag(*([1] * p + [-1] * q)); E = sp.eye(n)
        cols = []; names = []; used = set()
        for (i, j, m) in planes:
            cols.append(E[:, i] + E[:, p + j]); names.append('u%d' % i); used |= {i, p + j}
        for kk in [kk for kk in range(n) if kk not in used]:
            cols.append(E[:, kk]); names.append(('e%d' % kk) if kk < p else ('f%d' % (kk - p)))
        for (i, j, m) in planes:
            cols.append(t**m * (E[:, i] - E[:, p + j])); names.append("w'%d" % i)
        y = sp.Matrix.hstack(*cols)
        g = gfun(E, p, q)
        T = sp.Symbol('T')
        gstar = g.T.applyfunc(lambda e: sp.conjugate(e.subs(t, T))).subs(sp.conjugate(T), 1 / t)
        unitary = sp.simplify(gstar * J * g - J) == sp.zeros(n)
        Mx = sp.simplify(y.inv() * g * y)
        poly = not any(sp.denom(sp.together(e)).has(t) for e in Mx)
        inv0 = sp.simplify(Mx.det().subs(t, 0)) != 0 if poly else False
        print(label, '| in LU(p,q):', unitary, '| preserves Lambda_m:', poly and inv0)
        print('   induced on Q_m in basis', names, ':', sp.simplify(Mx.subs(t, 0)).tolist())
    u = lambda E, p, k: E[:, k] + E[:, p + k]
    w = lambda E, p, k: E[:, k] - E[:, p + k]
    def dual(E, p, vecs):
        B = sp.Matrix.hstack(*vecs); return B.inv()
    pl = [(0, 0, 2), (1, 1, 1)]
    # real side, U(2,2), m=(2,1): u0 (wt 2), u1 (wt 1), w'1 (wt -1), w'0 (wt -2)
    def X_WU(E, p, q):                      # i=1, j=0: w_j -> s z^{-m_j} u_i, w_i -> -conj(s) z^{m_j} u_j
        D = dual(E, p, [u(E, p, 0), u(E, p, 1), w(E, p, 0), w(E, p, 1)])
        X = s * t**-2 * u(E, p, 1) * D[2, :] - sp.conjugate(s) * t**2 * u(E, p, 0) * D[3, :]
        return sp.eye(4) + X
    check(2, 2, pl, "real  W'_{-2} -> U_1", X_WU)
    def X_WU_diag(E, p, q):                 # i=j=0 (referee's diagonal case): w_0 -> (s z^{-2} - conj(s) z^2) u_0
        D = dual(E, p, [u(E, p, 0), u(E, p, 1), w(E, p, 0), w(E, p, 1)])
        X = (s * t**-2 - sp.conjugate(s) * t**2) * u(E, p, 0) * D[2, :]
        return sp.eye(4) + X
    check(2, 2, pl, "real  W'_{-2} -> U_2 (diagonal root)", X_WU_diag)
    def X_UU(E, p, q):
        D = dual(E, p, [u(E, p, 0), u(E, p, 1), w(E, p, 0), w(E, p, 1)])
        return sp.eye(4) + s * u(E, p, 0) * D[1, :] - sp.conjugate(s) * w(E, p, 1) * D[2, :]
    check(2, 2, pl, "real  U_1 -> U_2", X_UU)
    def X_WW(E, p, q):
        D = dual(E, p, [u(E, p, 0), u(E, p, 1), w(E, p, 0), w(E, p, 1)])
        return sp.eye(4) + s * t**-1 * w(E, p, 1) * D[2, :] - sp.conjugate(s) * t * u(E, p, 0) * D[1, :]
    check(2, 2, pl, "real  W'_{-2} -> W'_{-1}", X_WW)
    pl2 = [(0, 0, 1)]
    def X_VU(E, p, q):
        u0, w0, v = u(E, p, 0), w(E, p, 0), E[:, 1]
        D = dual(E, p, [u0, v, E[:, p + 1], w0])
        X = s * u0 * D[1, :] - 2 * sp.conjugate(s) * v * D[3, :]
        return sp.eye(4) + X + X * X / 2
    check(2, 2, pl2, "real  V_0 -> U (exp X, X^3=0)", X_VU)
    def X_WV(E, p, q):
        u0, w0, v = u(E, p, 0), w(E, p, 0), E[:, 1]
        D = dual(E, p, [u0, v, E[:, p + 1], w0])
        X = s * t**-1 * v * D[3, :] - sp.conjugate(s) / 2 * t * u0 * D[1, :]
        return sp.eye(4) + X + X * X / 2
    check(2, 2, pl2, "real  W' -> V_0 (exp X, X^3=0)", X_WV)
    # symmetric side: g = (A, B) block diagonal on (e's, f's); 'in LU(p,q)' is not expected here
    def g_block(A, B):
        return sp.diag(A, B)
    def S_UU(E, p, q):                      # u_1 -> u_0 needs m_0 < m_1: use m=(2,1) reversed roles: u_0 (m=2) -> u_1 (m=1)
        A = sp.eye(2); A[1, 0] = s; B = sp.eye(2); B[1, 0] = s; return g_block(A, B)
    check(2, 2, pl, "symm  U_2 -> U_1  (equal constant entries)", S_UU)
    def S_WW(E, p, q):                      # w'_1 (m=1) -> w'_0 (m=2): equal entries s t^{m_i - m_j}
        A = sp.eye(2); A[0, 1] = s * t; B = sp.eye(2); B[0, 1] = s * t; return g_block(A, B)
    check(2, 2, pl, "symm  W'_{-1} -> W'_{-2}  (equal entries s t)", S_WW)
    def S_UW(E, p, q):                      # u_1 -> w'_0 (m_0=2): opposite entries +-s t^{m_i}
        A = sp.eye(2); A[0, 1] = s * t**2; B = sp.eye(2); B[0, 1] = -s * t**2; return g_block(A, B)
    check(2, 2, pl, "symm  U_1 -> W'_{-2}  (opposite entries s t^2)", S_UW)
    def S_UW_diag(E, p, q):                 # u_0 -> w'_0
        A = sp.eye(2); A[0, 0] = 1 + s * t**2; B = sp.eye(2); B[0, 0] = 1 - s * t**2; return g_block(A, B)
    check(2, 2, pl, "symm  U_2 -> W'_{-2}  (diagonal)", S_UW_diag)
    def S_UV(E, p, q):                      # u_0 -> e_1 in V_0
        A = sp.eye(2); A[1, 0] = s; return g_block(A, sp.eye(2))
    check(2, 2, pl2, "symm  U -> V_0 cap E+", S_UV)
    def S_VW(E, p, q):                      # e_1 -> w'_0: e_1 -> e_1 + s t e_0
        A = sp.eye(2); A[0, 1] = s * t; return g_block(A, sp.eye(2))
    check(2, 2, pl2, "symm  V_0 cap E+ -> W'", S_VW)

# ----------------------------------------------------------------------------
def random_search(trials=300, seed=0):
    rnd = random.Random(seed)
    G = [1, 1, -1, -1]
    e1, e2, f1, f2 = [vec(*r) for r in sp.eye(4).tolist()]
    u1, w1, u2, w2 = add(e1, f1), add(e1, f1, -1), add(e2, f2), add(e2, f2, -1)
    basis = [u1, w1, u2, w2]
    cnt = collections.Counter()
    for trial in range(trials):
        base = [{0: u1}, {2: w1}, {0: u2}, {0: w2}]
        gens = []
        for g0 in base:
            g = {e: list(v) for e, v in g0.items()}
            for bvec in basis:
                for d in range(2):
                    if rnd.random() < 0.25:
                        c = sp.Rational(rnd.randint(-9, 9), 10) + I * sp.Rational(rnd.randint(-9, 9), 10)
                        if c == 0: continue
                        g[d] = add(g.get(d, [0] * 4), bvec, c / 10)
            gens.append(g)
        try:
            lo, N = certified_bounds(gens, 4)
        except AssertionError:
            cnt['generators not a basis'] += 1; continue
        h, a = splitting(gens, 4, G)            # asserts rank n and degree -n
        cnt[mtype(a)] += 1
    print("exact random search near Lambda_(2) + Lambda_empty (%d trials):" % trials, dict(cnt))

if __name__ == "__main__":
    run_tables(); run_roots(); random_search()
