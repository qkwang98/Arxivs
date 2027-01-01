"""
Independent recomputation of the incidence numbers in Appendix A of the response (v14a).
Genus 2 curve X, V general stable of rank 2 and degree 0, L general of degree 1,
pencil P of extensions 0 -> V(1) -> E -> L -> 0.  The unknown subregular multiplicity is kept symbolic.

Conventions.  p = point class on X.  For a family of line bundles of degree d over a curve T,
c_1 = d*p + mu + (base part), and mu_f * mu_g = -B(f,g) [pt], where
B(f,g) = deg (f+g)^*theta - deg f^*theta - deg g^*theta  (so mu_f^2 = -2 deg f^*theta).
theta^2 = 2 on the Jacobian; the Abel curve has class theta; multiplication by n multiplies
divisor classes by n^2 (pull-back and push-forward of curve classes on an abelian surface).
"""
from fractions import Fraction as Fr
import sympy as sp

g = 2
theta2 = 2  # theta.theta on Jac(X), g = 2

print("=== 1. total degree ===")
# K-class of End_0(E) K = End(V)K + V L^-1 K (1) + V^* L K (-1); chi on X = 4, 0, 4.
chi_EndVK = 4 * (2 * g - 2) + 4 * (1 - g)
chi_VLinvK = 2 * (-1 + 2 * g - 2) + 2 * (1 - g)
chi_VdLK = 2 * (1 + 2 * g - 2) + 2 * (1 - g)
rankA = chi_EndVK + chi_VLinvK + chi_VdLK
degA = 0 * chi_EndVK + 1 * chi_VLinvK - 1 * chi_VdLK
total = 2 ** 3 * 3 ** 5 * (-degA)
print("rank A =", rankA, " deg A =", degA, " total length =", total)

print("\n=== 2. raw label 5 (bottom line of degree 0) ===")
# U = L(-x); liftable iff e in the plane of principal parts V_x L_x^-1 T_x: rank-2 subbundle of degree
deg_planes = 0 + 2 * (-1 - (2 * g - 2))
N5 = -deg_planes
print("degree of the scroll =", N5)

print("\n=== 3. raw label 2 (top line Q of degree 1, Q in Theta) ===")
Theta_class = 2            # Theta = 2 theta in Pic^1 (theta divisor of the rank-2 bundle)
Theta_sq = Theta_class ** 2 * theta2
genus_Theta = Theta_sq // 2 + 1
# GRR on X x Pic^1 with c_1(Poincare) = d p + mu, mu^2 = -2 p theta, td = 1 - p:
#   R pi_*(P^-1 L K): ch = 1 - theta          -> line Hom(Q, LK) has c_1 = -theta
#   R pi_*(V^* P)   : ch = -2 theta, ch_2 = 0 -> R^1 = i_* M, deg M = Theta^2/2, Hom(V,Q) = M(-Theta)
deg_HomQLK = -1 * Theta_class * theta2
deg_M = Fr(Theta_sq, 2)
deg_HomVQ = deg_M - Theta_sq
deg_eta = deg_HomQLK + deg_HomVQ          # degree of the tautological line of eta_Q = sigma q
d_pencil = -deg_eta                        # degree of the map Theta -> P^1 cut by the pencil
N2 = 2 * d_pencil + 2 * genus_Theta - 2    # Riemann-Hurwitz
print("Theta^2 =", Theta_sq, " genus =", genus_Theta, " deg Hom(Q,LK) =", deg_HomQLK,
      " deg Hom(V,Q) =", deg_HomVQ, " pencil degree =", d_pencil, " ramification N2 =", N2)

print("\n=== 4. regular label (2,0): U = L(-D), N = LK(-2D) maximal subline ===")
# T2 = pull-back of the maximal-subline curve (class 2 theta) under O(D) -> LK(-2D): class 4 * 2 theta
T2_theta = 4 * Theta_class * theta2        # T2 . theta = 16
p, u, mu = sp.symbols('p u mu')            # formal; products handled by hand below
mu2 = -2 * T2_theta                        # mu_D^2 = -32
coefD_u = T2_theta                         # number of D in T2 through a given point = T2.theta = 16
coefN_u = -4 * 16                          # canonical subsheaf N_can in V: -4 per point of Theta^-, 16-fold cover
# [D] = 2p + mu + 16u ;  c1(N) = -p - 2mu - 64u ;  deg S = int ((c1(N)-p)[D] + [D]^2/2 - p[D])
def prod(a, b, musq):
    # a, b = (coef p, coef mu, coef u); p.u = 1, mu.mu = musq, others 0
    return a[0] * b[2] + a[2] * b[0] + a[1] * b[1] * musq
D_cls = (2, 1, coefD_u)
N_cls = (-1, -2, coefN_u)
Nmp = (N_cls[0] - 1, N_cls[1], N_cls[2])
degS = prod(Nmp, D_cls, mu2) + Fr(prod(D_cls, D_cls, mu2), 2) - prod((1, 0, 0), D_cls, mu2)
N20 = -degS
print("T2.theta =", T2_theta, " mu^2 =", mu2, " deg S =", degS, " flags on a pencil N20 =", N20)
# cross-check: ramification of D -> T2 equals T2 . (curve of doubled points, class 4 theta)
branch = -2 * (-Fr(prod(D_cls, D_cls, mu2), 2) - prod((1, 0, 0), D_cls, mu2))
print("   consistency: branch points of D/T2 =", branch, " vs T2.(4 theta) =", 8 * 4 * theta2)

print("\n=== 5. regular label (1,2) ===")
print("image in P^3 is a curve (Q in Theta, x among finitely many, e a single point): N12 = 0")

print("\n=== 6. regular label (0,1): incidence curve F and its numbers ===")
# T -> X etale of degree 81; B_T(x,x) = 2*81*g = 324; U = (2/3) x, Q = -(1/3) x, Q-U = -x
BT = 2 * 81 * g
mUU, mQQ, mUQ = -Fr(4, 9) * BT, -Fr(1, 9) * BT, Fr(2, 9) * BT
u_, h_ = sp.symbols('u h')
def trunc(e):
    e = sp.expand(e)
    return sp.expand(e.subs({u_ ** 2: 0, h_ ** 2: 0}))
# GRR results (coefficient of p after multiplying by td = 1 - p), computed by hand in the review:
chS = 1 - 72 * 3 * u_ - 144 * u_ * h_      # ch(R pi_* E U0^-1)
chR = 2 - 54 * u_ - 2 * h_ + 36 * u_ * h_  # ch(R pi_* E^* Q0)
chW = 2 - 162 * u_                         # ch(pi_* Q0 U0^-1)
# recompute them symbolically to make sure
P_, MU, MQ = sp.symbols('P MU MQ')
def red(e):
    e = sp.expand(e)
    e = e.subs({P_ ** 2: 0, u_ ** 2: 0, h_ ** 2: 0})
    e = sp.expand(e)
    # p*mu = 0, u*mu = 0, mu*mu -> numbers * P*u
    e = e.subs({MU ** 2: mUU * P_ * u_, MQ ** 2: mQQ * P_ * u_, MU * MQ: mUQ * P_ * u_})
    e = sp.expand(e)
    e = e.subs({P_ * MU: 0, P_ * MQ: 0, u_ * MU: 0, u_ * MQ: 0}) if False else e
    return sp.expand(e)
def expo(c):   # exp of a degree-one class on a threefold X x T x P, truncated by the relations
    return 1 + c + c ** 2 / 2 + c ** 3 / 6
def clean(e):
    e = sp.expand(e)
    for _ in range(4):
        e = sp.expand(e.subs({MU ** 3: 0, MQ ** 3: 0}))
        e = sp.expand(e.subs({MU ** 2: mUU * P_ * u_, MQ ** 2: mQQ * P_ * u_}))
        e = sp.expand(e.subs({MU * MQ: mUQ * P_ * u_}))
        e = sp.expand(e.subs({P_ ** 2: 0, u_ ** 2: 0, h_ ** 2: 0}))
    # kill p*mu, u*mu and odd mu terms (they integrate to zero over X)
    e = sp.expand(e.subs({MU: 0, MQ: 0}))
    return e
td = 1 - P_
chE = 2 * (1 + h_) + (1 + P_)
chEd = 2 * (1 - h_) + (1 - P_)
S_ = clean(chE * expo(P_ - MU) * td).coeff(P_, 1)
R_ = clean(chEd * expo(2 * P_ + MQ) * td).coeff(P_, 1)
W_ = clean(expo(3 * P_ + MQ - MU) * td).coeff(P_, 1)
print("ch S =", sp.expand(S_), "| ch R =", sp.expand(R_), "| ch W =", sp.expand(W_))
assert sp.expand(S_ - chS) == 0 and sp.expand(R_ - chR) == 0 and sp.expand(W_ - chW) == 0
def chern_from_ch(ch):
    rk = ch.subs({u_: 0, h_: 0})
    c1 = sp.expand(ch - rk - ch.coeff(u_, 1).coeff(h_, 1) * u_ * h_)
    ch2 = ch.coeff(u_, 1).coeff(h_, 1) * u_ * h_
    c2 = trunc((c1 ** 2 - 2 * ch2) / 2)
    return rk, c1, c2
rkS, c1S, c2S = chern_from_ch(chS); rkR, c1R, c2R = chern_from_ch(chR); rkW, c1W, c2W = chern_from_ch(chW)
segS = [1, -c1S, trunc(c1S ** 2 - c2S)]
segR = [1, -c1R, trunc(c1R ** 2 - c2R)]
print("s(S) =", segS, " s(R) =", segR, " c(W) =", (c1W, c2W))
l, r0 = sp.symbols('l r0')
def push(expr):
    """push forward a polynomial in l, r0 with coefficients in u,h: l^i r0^j -> s_i(S) s_{j-1}(R)"""
    expr = sp.Poly(sp.expand(expr), l, r0)
    tot = 0
    for (i, j), c in expr.terms():
        si = segS[i] if i < 3 else 0
        sj = segR[j - 1] if 1 <= j <= 3 else 0
        tot += c * si * sj
    return trunc(tot).coeff(u_, 1).coeff(h_, 1)
G = (l + r0) ** 2 + c1W * (l + r0) + c2W
iu, ih, il, ir = push(u_ * G), push(h_ * G), push(l * G), push(r0 * G)
print("int_F (u, h, l, r0) =", (iu, ih, il, ir))

# classes on X x F: delta = point class of F
degFT = iu
mUU_F, mQQ_F, mUQ_F = mUU * degFT, mQQ * degFT, mUQ * degFT
def pr(a, b):
    # a,b = dict with keys p, d (delta), U, Q (coefficients of mu_U, mu_Q)
    return a['p'] * b['d'] + a['d'] * b['p'] + a['U'] * b['U'] * mUU_F + a['Q'] * b['Q'] * mQQ_F \
        + (a['U'] * b['Q'] + a['Q'] * b['U']) * mUQ_F
cU = dict(p=-1, d=-il, U=1, Q=0)
cQ = dict(p=2, d=ir, U=0, Q=1)
cE = dict(p=1, d=2 * ih, U=0, Q=0)
c2E = Fr(pr(cE, cE), 1) / 2
add = lambda a, b, s=1: {k: a[k] + s * b[k] for k in a}
c2_EUQ = c2E - pr(cE, add(cU, cQ)) + pr(cU, cU) + pr(cU, cQ) + pr(cQ, cQ)
print("int c_2(E - U - Q) on X x F (number of boundary points) =", c2_EUQ)

# degree of the determinant line, recomputed directly on X x F
cB = add(add(cE, cU, -1), cQ, -1)
cK = dict(p=2, d=0, U=0, Q=0)
M1 = add(add(cK, cU), cQ, -1)                  # K U Q^-1 : fibrewise K^-1(x), R^1 of rank 2
M2 = add(add(cK, cB), cQ, -1)                  # K B Q^-1 : fibrewise trivial
M3 = add(add(cK, cU), cB, -1)                  # K U B^-1 : fibrewise O(x)
deg_R1_M1 = -(Fr(pr(M1, M1), 2) - pr(dict(p=1, d=0, U=0, Q=0), M1))   # c_1(R pi_*) = int (c^2/2 - p c); R^1 => minus
assert M2['p'] == 0 and (M2['U'] * Fr(2, 3) + M2['Q'] * Fr(-1, 3)) == 0, "M2 must be pulled back from F"
deg_J2 = M2['d']
deg_Gamma_u = 81 * degFT                       # [Gamma_x] = p + mu_x + 162 delta
deg_J1 = M3['d'] - deg_Gamma_u
degL = deg_R1_M1 - deg_J1 - deg_J2
print("deg det R^1(KUQ^-1) =", deg_R1_M1, " deg J1 =", deg_J1, " deg J2 =", deg_J2, " => deg of determinant line =", degL)

print("\n=== 7. boundary points counted directly, without Chern classes of F ===")
# lower defects: s vanishes at y; U(y) = L(-x') forces e on the scroll (N5 points of the pencil),
# and O(2x + 3y) = fixed line bundle of degree 5: the map (x,y) -> 2x+3y has degree 2 a^2 b^2
lower = N5 * 2 * 2 ** 2 * 3 ** 2
# upper defects: t vanishes at y; Q' = Q(-y) in Theta, e = e(Q') in the pencil, x + 3y = c - 3Q';
# the curve Theta~ of (Q',x,y) has class 18 (2 p1 + 18 p2 - 3 mu_Delta) in X x X; count jumps of
# Hom(U, P_2), P_2 = ker(E -> Q'), U = Q' K^-2 (x+y), by c_1 of R pi_*(U^-1 P_2).
cl = (2 * 18, 18 * 18, -3 * 18)                # coefficients of p1, p2, mu_Delta ; mu_Delta^2 = -4
dx, dy = cl[1], cl[0]                          # degrees of the projections to x and to y
Bxx, Byy = 2 * g * dx, 2 * g * dy
Bxy = -cl[2] * (-4)                            # B(a_x,a_y) = [Theta~].(-mu_Delta)
Bxy = cl[2] * 4                                # = -216
Bqx = -Fr(Bxx + 3 * Bxy, 3); Bqy = -Fr(Bxy + 3 * Byy, 3); Bqq = -Fr(Bqx + 3 * Bqy, 3)
assert Bqq == 2 * 18 * Theta_class * theta2    # 18-fold cover of Theta, Theta.theta = 4
# on X x Theta~ (ut = point class): ch(P_2) = 2 + 72 ut - mu_Q - 144 p ut ; mu_U = (2/3) mu_x
# c_1 R pi_*(U^-1 P_2) = coefficient of p ut in ch(U^-1) ch(P_2) (1 - p)
deg18 = 18
hT = 8 * deg18                                 # pull-back of the hyperplane class of the pencil (degree 8 on Theta)
cQp_u = 4 * deg18 + hT                         # c_1(Q'_can) = p + mu_Q + (4*18 + 8*18) ut
muQQ = -Bqq
ch2_P2 = -Fr(muQQ, 2) - cQp_u                  # from ch(E) - ch(Q'), E = V(h) + L
c1_P2_u = 2 * hT - cQp_u
muUU = -Fr(4, 9) * Bxx
muUQ = -Fr(2, 3) * Bqx
top = ch2_P2 + c1_P2_u * 1 + (-1) * (-1) * muUQ + 2 * Fr(muUU, 2)   # (1 + p - mu_U + mu_U^2/2)(2 + c1 - mu_Q + ch2)
top -= c1_P2_u                                 # Todd: -p * (c1 part with ut)
upper = -top
print("lower defects =", lower, " upper defects =", upper, " total =", lower + upper)

print("\n=== 8. length equation with the subregular multiplicity symbolic ===")
m = sp.symbols('m_Z2')
N01 = degL + c2_EUQ
eq = sp.Eq(total, 3 * N01 + 9 * N20 + 27 * 0 + 243 * N5 + N2 * m)
print("N(0,1) = (deg of determinant line) + (simple poles) =", degL, "+", c2_EUQ, "=", N01)
print(eq, " =>  m_Z2 =", sp.solve(eq, m))
Bp = sp.symbols('B_pole')
print("general pole order B:  m_Z2 =", sp.simplify(sp.solve(sp.Eq(total, 3 * (degL + Bp) + 9 * N20 + 243 * N5 + N2 * m), m)[0]))
