"""
Local models at the two kinds of simple defect on the incidence curve F (Appendix A.3 of the response).
z = coordinate on X at the defect point y, lam = coordinate on F at the boundary point.
Frames e1,e2,e3 of E; u, b, q generators of U, B = det E/(UQ), Q.
"""
import sympy as sp
z, lam = sp.symbols('z lam')

print("== lower defect: s = (z, lam, 0)^T, t = (0,0,1) ==")
s = sp.Matrix([z, lam, 0]); t = sp.Matrix([[0, 0, 1]])
assert (t*s)[0] == 0
row = sp.Matrix([[-lam, z]])                       # P2 = <e1,e2> -> B,  v -> (s ^ v)/(e1^e2)
assert (row*s[:2, :])[0] == 0
split_D, split_star = sp.Matrix([-1/lam, 0]), sp.Matrix([0, 1/z])     # holomorphic on z-disc (lam != 0) / off y
assert (row*split_D)[0] == 1 and (row*split_star)[0] == 1
diff = (split_star - split_D).applyfunc(sp.simplify)
print("difference of splittings / s =", sp.simplify(diff[0]/s[0]), sp.simplify(diff[1]/s[1]),
      "  => beta = (1/lam) * [principal part 1/z at y] + holomorphic")
print("upper extension class is the push-forward along the holomorphic row", list(row), ": regular at lam = 0,")
print("  with value the image of H^1(K^-1(-y)) -> H^1(K^-1)   (row = (0, z) at lam = 0)")

print("== upper defect: s = (1,0,0)^T, t = (0, lam, z) ==")
s = sp.Matrix([1, 0, 0]); t = sp.Matrix([[0, lam, z]])
assert (t*s)[0] == 0
tbar = sp.Matrix([[lam, z]])                       # E/U = <e2,e3> -> Q
w = sp.Matrix([z, -lam])                           # generator of ker(tbar) = B
assert (tbar*w)[0] == 0
split_D, split_star = sp.Matrix([1/lam, 0]), sp.Matrix([0, 1/z])
assert (tbar*split_D)[0] == 1 and (tbar*split_star)[0] == 1
diff = (split_star - split_D).applyfunc(sp.simplify)
print("difference of splittings / w =", sp.simplify(diff[0]/w[0]), sp.simplify(diff[1]/w[1]),
      "  => alpha = -(1/lam) * [principal part 1/z at y] + holomorphic")
print("lower extension 0 -> U -> ker t = <e1, z e2 - lam e3> -> B -> 0 is an extension of bundles on X x F:")
print("  beta regular at lam = 0, value = image of H^1(K^-1(x-y)) -> H^1(K^-1(x))")

print("== orders ==")
for m in (1, 2, 3):
    # s = (z, lam^m, 0): pole of beta of order m; local c_2 = colength of (z, lam^m) = m
    print(f"  non-transverse model s = (z, lam^{m}, 0): pole order {m}, colength of (z, lam^{m}) = {m}")

print("== deformation complex at a lower defect (U, Q, x fixed): End E -> Hom(U,E)+Hom(E,Q) -> Hom(U,Q) ==")
A = sp.Matrix(3, 3, sp.symbols('A11 A12 A13 A21 A22 A23 A31 A32 A33'))
s0 = sp.Matrix([z, 0, 0]); t0 = sp.Matrix([[0, 0, 1]])
print("  A |-> (A s, -t A) =", list(A*s0), list(-t0*A))
print("  kernel of (b,c) |-> t b + c s:  b3 = -z c1 ;  image: b1, b2 in (z), c arbitrary")
print("  => middle cohomology = {(b1,b2) mod z}, length 2: b1 moves the zero, b2 smooths it (s = (z, eps, 0))")
