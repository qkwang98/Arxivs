"""Exact certificates for the companion-free rank-three calculation and related tests.
Requires Python 3.12 and SymPy 1.14.0. Uses no v14 computational modules.
"""
from math import comb, factorial
import sympy as S

if not __debug__:
    raise SystemExit("Please enable Python assertions.")

x, t = S.symbols("x t")
F = x*(x-1)
T = 4*x-11
Q = (x-2)*(x-3)*(x-4)
f = 1+F*Q
assert S.discriminant(f,x) == 38569
assert f.subs(x,S.Rational(11,4)) == S.Rational(2179,1024)
P = t**2*F*T**2 + 2*t*T-Q
assert S.expand((1+t*F*T)**2-f-F*P) == 0
delta = S.Poly(S.discriminant(P,x),t)
d = delta.set_modulus(13)
assert delta.degree() == d.degree() == 10 and d.gcd(d.diff()).is_one
assert int(d.LC()) % 13 == 11 and int(delta.discriminant()) % 13 == 6
print("Quintic discriminant", S.discriminant(f,x))
print("Pencil discriminant (mod 13)", d.as_expr())
print("Degree", d.degree(), "  GCD with derivative", d.gcd(d.diff()).as_expr())
print("Discriminant of the discriminant (mod 13)", int(delta.discriminant())%13)

# Satisfy both linearised trace conditions at N and the quadratic tr(Phi^2)
# condition by solving for the 31 entry of the second-order variation.
a,b,p,z = S.symbols("a b p z")
l,m,r = S.symbols("l m r")
X = S.Matrix([[p,l,m],[a,z,r],[0,b,-p-z]])
Y = S.Matrix(3,3,S.symbols("y0:9"))
Y[2,0] = -S.trace(X*X)/2
N = S.zeros(3,3)
N[0,2] = 1
U = S.Matrix(3,3,S.symbols("w0:9"))
M = N + t*X + t**2*Y + t**3*U
assert S.expand(S.trace(M*M)).coeff(t,2) == 0
D = S.Poly(M.det(),t)
assert D.nth(0) == D.nth(1) == 0
assert S.expand(D.nth(2)-a*b) == 0
assert S.expand(D.nth(3)-X.det()-a*Y[2,1]-b*Y[1,0]+z*Y[2,0]) == 0
assert S.expand(D.nth(3).subs({a:0,b:0})-z**3) == 0
be,al,ga = S.symbols("beta alpha gamma")
G = S.Matrix([[1,be,ga],[0,1,al],[0,0,1]])
X1 = S.expand(G*X*G.inv()+N*U-U*N)
assert [X1[1,0],X1[2,1],X1[1,1]] == [a,b,z+al*b-be*a]
print("Rank-three matrix identities, including arbitrary frame commutator: PASS")

def stars(deg, variables):
    if deg < 0:
        return 0
    if not variables:
        return int(deg == 0)
    return comb(deg+variables-1, variables-1)

def colength(n,g,k,power):
    # J = (c,u)(c,v) + m^n. Count ordinary powers by total degree.
    T = 2*(n-1)*(g-1)-1
    r,s,N = T-k,k-1,T+g
    assert r >= s >= 0
    length = comb(2*power+N-1,N)
    for j in range(1,power+1):
        for d in range(n*power-(n-2)*j,n*power-(n-2)*j+n-2):
            length += stars(d,N)
            for ell in range(2*j,d+1):
                allowed = stars(ell,T)
                for h in range(j):
                    allowed -= stars(h,1+r)*stars(ell-h,s)
                    allowed -= stars(h,1+s)*stars(ell-h,r)
                assert allowed >= 0
                length -= allowed*stars(d-ell,g)
    return length

def difference(values):
    while len(values)>1:
        values = [b-a for a,b in zip(values,values[1:])]
    return values[0]

def multiplicity(n,g,k):
    N = (2*n-1)*(g-1)
    values = [colength(n,g,k,j) for j in range(N+3)]
    e = difference(values[:N+1])
    assert e == difference(values[1:N+2]) == difference(values[2:N+3])
    print((n,g,k), "colengths from 0 through",N,values[:N+1],"multiplicity",e)
    if (n,g,k)==(3,2,1):
        for j,num in enumerate(values):
            assert num*60 == j*(j+1)*(63*j**3+207*j**2+208*j+62)
        assert e == factorial(5)*63//60
    return e

assert [multiplicity(*z) for z in [(3,2,1),(3,2,2),(4,2,2),(3,3,1)]] == [126,90,1920,29538]
v = S.symbols('v')
H = S.expand((1+v+v**2)**3*(1+v+v**2+v**3) + (v+v**3)*(1+v+v**2)**2)
assert [H.coeff(v,j) for j in range(10)] == [1,5,12,21,26,26,19,11,4,1]
assert H.subs(v,1) == 126
print("Hilbert bound",H)
A,B = S.symbols("A B")
f2 = t**2+A*t+B
assert S.expand(t**3-(t-A)*f2-(A**2-B)*t-A*B)==0
assert S.expand(S.discriminant(f2,t).subs(B,A**2)) == -3*A**2
print("Degree-two factor in t^3 and discriminant identity: PASS")
j1,j2 = S.symbols('j1 j2')
polars = [S.expand(2**3*3**5*(j1+j2)**4).coeff(j1,i).coeff(j2,4-i) for i in range(1,4)]
print("Interior polar coefficients from the total class",polars)
assert 1944-polars[0]+polars[1]-polars[2]+1944==0
print("Signed total including both axes: 0")
