"""
Section 2 of the response: local model of the Hilbert scheme of the n-fold thickened line Spec k[x,z]/(z^n)
on the chart where 1, z, ..., z^(m-1) is a basis of the quotient.  The ideal is (x - q(z), f(z)) with
f monic of degree m, and z^n lies in it iff f divides z^n.  Two different schemes appear in the literature:
  (i)  { f monic of degree m : f | z^n }                 -- all nearby subschemes; expected length C(n,m)
  (ii) { r : (z - r)^m | z^n }                            -- support forced to stay a single point; n-m+1
Needs a Singular binary: pass its path as argv[1].
"""
import subprocess, sys, shutil
from math import comb

SING = sys.argv[1] if len(sys.argv) > 1 else shutil.which("Singular")

def length_full(n, m):
    a = [f"a{i}" for i in range(1, m + 1)]
    f = f"z^{m}+" + "+".join(f"{a[i-1]}*z^{m-i}" for i in range(1, m + 1))
    script = f"""ring R=0,(z,{','.join(a)}),dp;
poly f={f};
poly r=reduce(z^{n},std(ideal(f)));
matrix C=coeffs(r,z);
ideal I=ideal(C);
ring S=0,({','.join(a)}),ds;
ideal I=imap(R,I);
print(vdim(std(I)));
quit;
"""
    # reduce() w.r.t. the single monic polynomial f in a block where z is the largest variable
    script = script.replace("ring R=0,(z,", "ring R=0,(z,").replace("),dp;", "),lp;")
    return int(subprocess.run([SING, "-q"], input=script, capture_output=True, text=True).stdout.split()[-1])

def length_punctual(n, m):
    script = f"""ring R=0,(z,r),lp;
poly g=z^{n};
poly f=(z-r)^{m};
poly rem=reduce(g,std(ideal(f)));
matrix C=coeffs(rem,z);
ideal I=ideal(C);
ring S=0,(r),ds;
ideal I=imap(R,I);
print(vdim(std(I)));
quit;
"""
    return int(subprocess.run([SING, "-q"], input=script, capture_output=True, text=True).stdout.split()[-1])

if __name__ == "__main__":
    ok = True
    for n in range(2, 8):
        row = []
        for m in range(1, n + 1):
            L, Pn = length_full(n, m), length_punctual(n, m)
            ok &= (L == comb(n, m)) and (Pn == n - m + 1)
            row.append(f"m={m}: {L} / {Pn}")
        print(f"n={n}:  " + "   ".join(row))
    print("full length = C(n,m) and single-support length = n-m+1 in all cases:", ok)
