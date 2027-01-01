"""Intersection arithmetic *conditional on* the geometry in the pencil note.
This only checks the Chow-ring arithmetic in the formulas displayed there.
"""
from sympy import expand, symbols, Poly
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
u,h,l,r = symbols("u h l r")
# Classes on T x P^1 use u^2=h^2=0, integral(uh)=1.
def degree(expr):
    return Poly(expand(expr),u,h).coeff_monomial(u*h)
# Compute s=c^{-1} from the Chern character through codimension two.
def segre(c1,ch2):
    return [1,-c1,expand(c1**2/2+ch2)]
S=segre(-216*u,-144*u*h)
R=segre(-54*u-2*h,36*u*h)
def integrate(f):
    comp = (l+r)**2-162*u*(l+r)
    terms = Poly(expand(f*comp),l,r).terms()
    return degree(sum(c*S[i]*R[j-1] for (i,j),c in terms if i<=2 and 1<=j<=3))
uF,hF,lF,rF = [integrate(f) for f in (u,h,l,r)]
print("Incidence degrees",uF,hF,lF,rF)
assert (uF,hF,lF,rF)==(2,324,144,540)
det = integrate(-l-r+243*u)
# (point on X, mixed class multiplier, pullback degree from F).
def product(A,B,mix_sq):
    x,m,d=A
    y,n,e=B
    return x*e+y*d+m*n*mix_sq
U=(-1,2,-lF)
Q=(2,-1,rF)
E=(1,0,2*hF)
def fprod(A,B):
    return product(A,B,-36*uF)
poles=2*hF-fprod(E,U)-fprod(E,Q)+fprod(U,U)+fprod(U,Q)+fprod(Q,Q)
print("Determinant degree, boundary degree, proposed contribution",det,poles,det+poles)
assert (det,poles)==(-198,1008)
D=(2,1,16)
N=(-1,-2,-64)
p=(1,0,0)
def prod(A,B):
    return product(A,B,-32)
twice=2*prod(N,D)-4*prod(p,D)+prod(D,D)
assert twice == -192
flags20=-twice//2
qcurve=2*8+8
scroll=2*(1+2)
total=2**3*3**5*4
remaining=total-3*(det+poles)-9*flags20-3**5*scroll
print("Total, residual, divisor",total,remaining,qcurve)
assert remaining%qcurve==0 and remaining//qcurve==126
print("Conditional pencil result",remaining//qcurve)
