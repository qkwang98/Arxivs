"""
Independent recomputation of the explicit-curve data used in Section 3 of the response (v14a),
and of the two length bounds.  Nothing is read from the author's archive.
"""
import itertools, math
import sympy as sp

x, t, y = sp.symbols('x t y')
f = 1 + x*(x-1)*(x-2)*(x-3)*(x-4)
print("disc_x(f) =", sp.discriminant(f, x), " (nonzero => smooth affine curve; odd degree => one smooth point at infinity)")

F = x*(x-1); T = 4*x-11; G = T*F; Q = (x-2)*(x-3)*(x-4)
R = t**2*T**2*F + 2*t*T - Q
print("(1+tG)^2 - f == F*R_t :", sp.expand((1+t*G)**2 - f - F*R) == 0)
print("f(11/4) =", f.subs(x, sp.Rational(11, 4)))

# base points of the pencil <G,H> in A = K^3(-D0): common zeros beyond simple vanishing on D0
# G = 0 at x in {0,1,11/4}; H = y-1 = 0 needs y = 1, i.e. x in {0,1,2,3,4}.  Common points: (0,1),(1,1) = D0,
# where x is a local parameter and G has simple zeros (G'(0), G'(1) != 0):
print("G'(0), G'(1) =", sp.diff(G, x).subs(x, 0), sp.diff(G, x).subs(x, 1), " => no base point in A")

Delta = sp.Poly(sp.discriminant(R, x), t)
print("deg_t Delta =", Delta.degree(), " leading coefficient =", Delta.LC())
print("Delta(t) =", Delta.as_expr())
D13 = sp.Poly(Delta.as_expr(), t, modulus=13)
print("Delta mod 13 =", D13.as_expr())
claimed = sp.Poly(-2*t**10+6*t**9-5*t**8+4*t**7-t**6+4*t**5-3*t**3+6*t**2+5*t+4, t, modulus=13)
print("  agrees with the polynomial printed in the response:", (D13 - claimed).is_zero)
print("  disc_t(Delta) mod 13 =", sp.discriminant(D13.as_expr(), t) % 13)
dd = sp.discriminant(Delta.as_expr(), t)
print("  disc_t(Delta) over Z is nonzero:", dd != 0, " (", len(str(abs(dd))), "digits )")
print("  gcd(Delta, Delta') over Q =", sp.gcd(Delta.as_expr(), sp.diff(Delta.as_expr(), t)))
# leading coefficient of R_t in x is 16 t^2: degree 4 for t != 0, so a root at infinity only for t = 0
print("lc_x(R_t) =", sp.Poly(R, x).LC())
# members through a point of D0: R_t(0) = 0 or R_t(1) = 0 ; is such a member singular there?
for x0 in (0, 1):
    for r in sp.roots(sp.Poly(R.subs(x, x0), t)):
        print(f"  member through x={x0}: t = {r},  dR/dx there = {sp.simplify(sp.diff(R, x).subs({x: x0, t: r}))}")
# t = 0: H = y - 1, zeros y = 1: x = 0..4 and one zero at infinity (pole order 5 < 6)
# t = oo: G, zeros x = 0, 1, 11/4 on both sheets.

print("\n--- determinant expansion around N = E_13 ---")
X = sp.Matrix(3, 3, sp.symbols('X11 X12 X13 X21 X22 X23 X31 X32 X33'))
Y = sp.Matrix(3, 3, sp.symbols('Y11 Y12 Y13 Y21 Y22 Y23 Y31 Y32 Y33'))
N = sp.zeros(3, 3); N[0, 2] = 1
s = sp.symbols('s')
Psi = N + s*X + s**2*Y
d = sp.Poly(sp.expand(Psi.det()), s)
tr2 = sp.Poly(sp.expand((Psi*Psi).trace()), s)
sub0 = {X[2, 0]: 0}
print("[s^1] tr Psi^2 =", tr2.coeff_monomial(s), "   [s^1] det =", d.coeff_monomial(s))
print("[s^2] det (X31=0) =", sp.factor(d.coeff_monomial(s**2).subs(sub0)))
c3 = d.coeff_monomial(s**3).subs(sub0)
print("[s^3] det - (det X + a Y32 + b Y21 - z Y31) =",
      sp.expand(c3 - (X.det().subs(sub0) + X[1, 0]*Y[2, 1] + X[2, 1]*Y[1, 0] - X[1, 1]*Y[2, 0])))
Y31 = sp.solve(tr2.coeff_monomial(s**2).subs(sub0), Y[2, 0])[0]
tri = {X[2, 0]: 0, X[1, 0]: 0, X[2, 1]: 0, X[2, 2]: -X[0, 0]-X[1, 1]}
print("cubic on a = b = 0 with tr X = 0:", sp.factor(c3.subs(Y[2, 0], Y31).subs(tri)))
# commutators with N and the change of z under unipotent conjugation
th = sp.Matrix(3, 3, sp.symbols('h11 h12 h13 h21 h22 h23 h31 h32 h33'))
print("[N, theta] =", (N*th - th*N).tolist())
al, be, ga = sp.symbols('alpha beta gamma')
g = sp.Matrix([[1, be, ga], [0, 1, al], [0, 0, 1]])
Xc = (g*X*g.inv()).applyfunc(sp.expand)
print("change of (X21, X32, X22) under conjugation, X31 = 0:",
      [sp.expand((Xc[i, j] - X[i, j]).subs(sub0)) for (i, j) in ((1, 0), (2, 1), (1, 1))])

print("\n--- lower bound: ordinary powers of J = (c^2, cu, cv) + m^3 in 5 variables ---")
def in_Jpower(e, s_):
    c, u, v, z1, z2 = e
    deg = sum(e)
    # e in J^s iff it is a product of j quadrics from {c^2,cu,cv} and s-j cubics, times anything
    for j in range(0, s_+1):
        # need c >= j, c+u+v >= 2j, deg - 2j >= 3(s-j)
        if c >= j and c + u + v >= 2*j and deg - 2*j >= 3*(s_ - j):
            return True
    return False
def colength(s_):
    n = 0
    for deg in range(0, 3*s_):
        for e in itertools.product(range(deg+1), repeat=4):
            if sum(e) <= deg:
                full = e + (deg - sum(e),)
                if not in_Jpower(full, s_):
                    n += 1
    return n
vals = [colength(s_) for s_ in range(0, 7)]
print("length(R/J^s), s = 0..6:", vals)
formula = [s_*(s_+1)*(63*s_**3+207*s_**2+208*s_+62)//60 for s_ in range(0, 7)]
print("closed formula of the response:", formula, " equal:", vals == formula)
dif = vals[:]
for _ in range(5):
    dif = [b - a for a, b in zip(dif, dif[1:])]
print("fifth differences:", dif, " => e(J) =", dif[0])

# brute-force membership test of the product criterion for small s (true ideal powers)
def gens():
    q = [(2,0,0,0,0), (1,1,0,0,0), (1,0,1,0,0)]
    cub = [e for e in itertools.product(range(4), repeat=5) if sum(e) == 3]
    return q, cub
def true_power_monomials(s_, maxdeg):
    q, cub = gens()
    base = {tuple([0]*5)}
    for _ in range(s_):
        new = set()
        for b in base:
            for g_ in q + cub:
                new.add(tuple(a + b_ for a, b_ in zip(b, g_)))
        base = new
    return base
for s_ in (1, 2, 3):
    gensP = true_power_monomials(s_, 3*s_)
    bad = 0
    for deg in range(0, 3*s_ + 1):
        for e in itertools.product(range(deg+1), repeat=4):
            if sum(e) <= deg:
                full = e + (deg - sum(e),)
                truth = any(all(a >= b for a, b in zip(full, g_)) for g_ in gensP)
                if truth != in_Jpower(full, s_):
                    bad += 1
    print(f"  membership criterion vs true J^{s_}: mismatches = {bad}")

print("\n--- upper bound series ---")
tt = sp.symbols('tt')
ser = sp.Poly(sp.expand((1+tt+tt**2)**3*(1+tt+tt**2+tt**3) + (tt+tt**3)*(1+tt+tt**2)**2), tt)
co = ser.all_coeffs()[::-1]
print("coefficients:", co, " sum =", sum(co))
