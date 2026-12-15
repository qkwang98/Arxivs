"""Numerical checks for Sections 8.3 and 8.4 of Paper II.

Run python3 -I anc/check_polarizations.py from the main directory.
The geometric inputs are the intersection and Chern class formulas
from Anghel [An1, Sections 3, 5 and 7]. The geometric assertions on
linear systems and the module-theoretic conclusions are proved in the text.
"""
from fractions import Fraction as F
from math import ceil
from sympy import symbols, expand, cancel

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

n, t, j = symbols("n t j", integer=True)

# Number of lines, ordinary double points, multiplicity of the remaining
# points, number of such points, coefficient of P in H, coefficient in L,
# number of points used in L. The last entry is ONE for dual Hesse.
data = {
    "Hesse":      (12, 12, 4,  9, 4, 3, 9),
    "Dual Hesse": ( 9,  0, 3, 12, 6, 1, 1),
    "Quadrangle": ( 6,  3, 3,  4, 3, 2, 4),
}

# Normalized D(t), W(t), s, floor numerator shift and denominator,
# first standard and integral-step exponents, allowed gaps for maximal t.
target = {
    "Hesse": (7+6*t, 18*n-21+9*(n-1)*t, 3*n**2-11, 7, 2, 3, 4, {3, 6}),
    "Dual Hesse": (24+10*t, 24*n-30+(5*n-7)*t, 2*n**2-13, 19, 5, 5, 10, {1, 3, 5}),
    "Quadrangle": (5+4*t, (n-2)*(5+2*t), (n**2-10)/3, 26, 12, 6, 10, {1, F(8,3), F(11,3), 4}),
}
special = {("Dual Hesse", 10): 12, ("Quadrangle", 10): 3}


def invariants(name, m, u):
    """Return three times signature, degree and canonical product, divided by N."""
    k, t2, r, count, a, v, selected = data[name]
    c = (r-2)*(m-1)-1
    h = (k-3)*m-k
    k2 = h*h-count*c*c
    # Euler numbers of the open complement, open lines, double points
    # and exceptional curves in the resolved cover, divided by N.
    incidence = 2*t2+r*count
    e = ((3-2*k+incidence-t2-count)*m*m+(2*k-incidence)*m+t2
         +count*(r-(r-2)*m))
    degree = (a+v*u)**2-selected*(1+u)**2-(count-selected)
    kh = h*(a+v*u)-c*(count+selected*u)
    return k2-2*e, degree, kh


def numbers(name, m, u):
    sig3, degree, kh = invariants(name, m, u)
    return F(sig3, 3), degree, F(kh, degree)


def verify(name):
    k, t2, r, count, a, v, selected = data[name]
    D, W, S, shift, den, standard, first, gaps = target[name]
    assert 2*t2+count*r*(r-1) == k*(k-1)
    assert v*v == selected
    sig3, degree, kh = invariants(name, n, t)
    assert expand(sig3-3*S) == expand(degree-D) == expand(kh-W) == 0
    assert S.subs(n, standard-1) <= D.subs(t, 0) < S.subs(n, standard)
    step = D.diff(t)
    assert step == 2*(a*v-selected) > 0
    assert S.subs(n, first) > 2*step
    # W/D is nonincreasing for n>=2, strictly decreasing for n>=3.
    diff = expand(W*step-W.diff(t)*D)
    assert diff.diff(n).is_positive and diff.subs(n, 2) >= 0
    bound = cancel(W.diff(t)/step)
    # On the refined ray t=b/e grows quadratically with n. The limit
    # of W(t)/(n D(t)) is the linear coefficient of W'(t)/D'(t).
    assert bound.diff(n) == (F(3, 2) if name == "Hesse" else F(1, 2))
    assert step == 2*(a-1)
    start = {"Hesse": 5, "Dual Hesse": 12, "Quadrangle": 12}[name]
    assert bound.diff(n).is_positive and bound.subs(n, start) >= 5
    # Verify the maximal choice for all n by reducing n modulo den.
    found = set()
    for i in range(den):
        m = den*j+i
        u = den*j**2+2*i*j+(i*i-shift)//den
        assert 0 <= expand(m**2-shift-den*u) < den
        gap = expand(S.subs(n, m)-D.subs(t, u))
        assert not gap.free_symbols and 0 < gap <= step
        found.add(F(int(gap.p), int(gap.q)))
        if name == "Dual Hesse":
            assert (gap == 1) == (i % 5 in (2, 3))
        if name == "Quadrangle":
            assert (gap == 1) == (i % 6 in (2, 4))
    assert gaps == found
    # For smaller exponents solve D < s < 2D and W > 5D on the real ray,
    # then exhaust all integral t >= 0 with D(t) < s.
    for m in range(2, first):
        sig3, A, B = invariants(name, m, 0)
        _, d1, w1 = invariants(name, m, 1)
        h, w = d1-A, w1-B
        assert h > 0 and 5*h > w
        lo = F(sig3-6*A, 6*h)
        hi = min(F(sig3-3*A, 3*h), F(B-5*A, 5*h-w))
        if (name, m) == ("Dual Hesse", 9):
            assert (lo, hi) == (F(101, 20), F(11, 2))
        else:
            assert hi <= max(0, lo)
        u = 0
        while True:
            sig, degree, slope = numbers(name, m, u)
            if degree >= sig:
                break
            assert not (sig < 2*degree and slope > 5)
            u += 1
    for m in range(first, 10001):
        u = special.get((name, m), (m*m-shift)//den)
        sig, degree, slope = numbers(name, m, u)
        assert u >= 0 and degree < sig < 2*degree and slope > 5
        if (name, m) not in special:
            assert sig-degree in gaps and numbers(name, m, u+1)[1] >= sig
        if m in (first, 10, 11, 12, 14):
            print(name, "n =", m, "t =", u, "sigma/d =", sig/degree, "lambda =", slope)
    print(name, "checks passed through n=10000. Maximal integral-step gaps:", sorted(found))


for family in data:
    verify(family)
assert numbers("Hesse", 4, 4)[2] == F(159, 31)
assert numbers("Dual Hesse", 11, 20)[2] == F(597, 112)
assert numbers("Dual Hesse", 10, 12) == (187, 144, F(121, 24))
assert numbers("Quadrangle", 10, 3) == (30, 17, F(88, 17))
assert numbers("Quadrangle", 14, 14) == (62, 61, F(396, 61))
assert numbers("Dual Hesse", 7, 0) == (85, 24, F(23, 4))
assert numbers("Quadrangle", 8, 0) == (18, 5, 6)
assert numbers("Quadrangle", 6, 0) == (F(26, 3), 5, 4)

# The plane curve at n=9. Global generation here uses the six lines
# in the proof, since the degree is below twice the genus.
b = 6*9-6
u = F(b, 9)
assert u == F(16, 3) and b < (9-1)*(9-2)
sig, degree, slope = numbers("Dual Hesse", 9, u)
assert (sig, degree, degree*slope) == (149, F(232, 3), F(1166, 3))
assert 1 < sig/degree == F(447, 232) < 2 and slope == F(583, 116) > 5
print("Dual Hesse n = 9 t =", u, "sigma/d =", sig/degree, "lambda =", slope)
print("First exponents (Hesse, dual Hesse, quadrangle):",
      "4, 10, 10 for integral t and 4, 9, 10 on the numerical rays.")

# For points of multiplicity >= 3, T is their count and J the sum of
# their multiplicities. The pair count gives their second moment J2.
k, r, nu = symbols("k r nu", integer=True)
T, J, t2 = symbols("T J t2", integer=True)
J2 = k*(k-1)-2*t2+J
Q = 3-k+J-2*T
K2 = (((k-3)*n-k)**2 - (n-1)**2*J2
      - 2*(n-1)*(1-2*n)*J - (1-2*n)**2*T)
euler = ((3-2*k+t2+J-T)*n**2 + (2*k-2*t2-J)*n + t2 + J - (J-2*T)*n)
s = 1-T+Q*(n**2-1)/3
assert expand(K2-2*euler-3*s) == 0
assert expand(s-((nu+1)**2-T)-Q*(n**2-1)/3+nu*(nu+2)) == 0
assert expand(((k-3)*n-k)-((r-2)*(n-1)-1)-((k-r-1)*n-k+r-1)) == 0
assert expand((nu+1+t)**2-(1+t)**2-((nu+1)**2-1)-2*nu*t) == 0


def one_point(lines, counts, twist):
    """Test both step sizes, using counts of points of multiplicity >= 3."""
    total = sum(counts.values())
    q = 3-lines+sum((i-2)*c for i, c in counts.items())
    d0 = (twist+1)**2-total
    for m in range(2, 201):
        sig = 1-total+F(q*(m*m-1), 3)
        if q <= 0:
            assert sig <= 0
            continue
        assert (sig > d0) == (q*(m*m-1) > 3*twist*(twist+2))
        if sig <= d0:
            continue
        for i in counts:
            assert 3 <= i <= lines-2
            e = m**(i-2)
            twice_g = 2+e*((i-2)*m-i)
            assert twice_g-2 == -2*m*e+i*(m-1)*e
            assert (e*(sig-d0)).denominator == 1
            # Scale 1 gives integral multiples, e gives twists on the curve.
            for scale in (1, e):
                last = ceil(scale*(sig-d0)/(2*twist))-1
                d = d0+F(2*twist*last, scale)
                assert last >= 0 and d < sig <= d+F(2*twist, scale)
                if scale == e:
                    gap = e*(sig-d)
                    assert gap.denominator == 1 and 1 <= gap <= 2*twist
                if m >= 100:
                    assert scale == 1 or last >= twice_g
                    assert d >= F(q*m*m, 6)
                    assert 0 < scale*m*m*(sig/d-1) <= F(12*twist, q)


for lines, _, mult, count, a, _, _ in data.values():
    # Hesse and the quadrangle have the same normalized degree function
    # on the one-point ray and the pencil ray, since both have step 2(a-1).
    one_point(lines, {mult: count}, a-1)
one_point(7, {3: 3, 4: 1}, 3)  # mixed multiplicities, equality at n=10, t=3
one_point(7, {6: 1}, 5)       # Q = 0
one_point(7, {}, 1)           # Q < 0
print("One-point signature identity checked symbolically.")
print("Both step sizes, integral scaled gaps and genus bounds checked on sample arrangements.")
print("All numerical checks passed.")
