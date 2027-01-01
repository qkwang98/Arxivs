"""
Commutative-algebra test of the two bounds in Section 3 of the response, independent of any geometry:
five power series in k[[c,u,v,z1,z2]], k = F_32003, with quadratic parts c^2, cu, cv, 0, 0 and
random terms of degrees 3, 4 (and 5).  Section 3 predicts colength exactly 126 and tangent-cone Hilbert
function 1,5,12,21,26,26,19,11,4,1 whenever the cubic terms satisfy its two non-degeneracy conditions,
and colength >= 126 (or infinite) always.
Needs a Singular binary: pass its path as argv[1].
"""
import itertools, random, subprocess, sys, shutil

SING = sys.argv[1] if len(sys.argv) > 1 else shutil.which("Singular")
P = 32003
V = ["c", "u", "v", "z1", "z2"]

def monos(d, vars_=V):
    out = []
    for e in itertools.product(range(d + 1), repeat=len(vars_)):
        if sum(e) == d:
            out.append("*".join(f"{v}^{k}" for v, k in zip(vars_, e) if k) or "1")
    return out

def rnd(d, rng, vars_=V):
    return "+".join(f"{rng.randrange(1, P)}*{m}" for m in monos(d, vars_))

def run(gens):
    script = f"ring r={P},({','.join(V)}),ds;\nideal I={','.join(gens)};\nideal s=std(I);\n" \
             "print(vdim(s));\nif (vdim(s)>=0) {{ print(hilb(s,2)); }}\nquit;\n".replace("{{", "{").replace("}}", "}")
    out = subprocess.run([SING, "-q"], input=script, capture_output=True, text=True, timeout=3000).stdout.split()
    return out

def generic(seed, top=5):
    rng = random.Random(seed)
    quad = ["c^2", "c*u", "c*v", "0", "0"]
    return [q + "+" + "+".join(rnd(d, rng) for d in range(3, top + 1)) for q in quad]

if __name__ == "__main__":
    for seed in (1, 2, 3):
        print("generic higher terms, seed", seed, "->", " ".join(run(generic(seed))))
    # cubic terms only (homogeneous-plus-quadratic model)
    print("cubic terms only, seed 7 ->", " ".join(run(generic(7, top=3))))
    # a degenerate choice violating the second condition: all cubic parts restricted to c = 0 are made
    # proportional to (0, u, v, 0, 0) along z1 = z2 = 0, i.e. there is a projective zero of
    # (P1, P2, T0, u D2 - v D1) at (u:v:z1:z2) = (1:0:0:0)
    rng = random.Random(11)
    S = ["u", "v", "z1", "z2"]
    def rnd_vanishing_at_u(d):   # random form in u,v,z1,z2 of degree d with no u^d term
        return "+".join(f"{rng.randrange(1, P)}*{m}" for m in monos(d, S) if m != f"u^{d}")
    f0 = "c^2+" + rnd_vanishing_at_u(3) + "+c*(" + rnd(2, rng) + ")+" + rnd(4, rng)
    f1 = "c*u+u^3+" + rnd_vanishing_at_u(3) + "+c*(" + rnd(2, rng) + ")+" + rnd(4, rng)
    f2 = "c*v+" + "+".join(f"{rng.randrange(1, P)}*{m}" for m in monos(3, S) if m not in ("u^3", "u^2*v")) \
         + "+c*(" + rnd(2, rng) + ")+" + rnd(4, rng)
    g1 = rnd_vanishing_at_u(3) + "+c*(" + rnd(2, rng) + ")+" + rnd(4, rng)
    g2 = rnd_vanishing_at_u(3) + "+c*(" + rnd(2, rng) + ")+" + rnd(4, rng)
    print("degenerate cubic terms (projective zero at u-axis) ->", " ".join(run([f0, f1, f2, g1, g2])))
