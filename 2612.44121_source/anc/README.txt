Jets, differential constants and vector fields on fat points
Viktor Lopatkin

Run all finite checks with one file
-----------------------------------
A reader who wants only the computations can download verify_all.py
alone. In the directory containing that file, run

    python3 verify_all.py

Python 3.9 or later is sufficient. There are no packages to install,
data files to supply or options to set. The program performs integer,
rational and modular computations and prints a summary for the five
counterexamples and both equality examples. A discrepancy raises an
exception and produces a nonzero exit status.

From the root of the full source archive the corresponding commands are

    python3 anc/verify_all.py > all.txt
    diff -u anc/verify_all.txt all.txt

An empty diff means the output agrees with the supplied reference.
The script also works without the reference file. It was tested alone
with Python 3.9.6 and 3.14.0. Its summary uses Delta = d(A) - n + 1.

Build the article
-----------------
Start in the directory containing FatPoints.tex. This is the only TeX
entry point. A full TeX Live installation with pdfLaTeX suffices.
The bibliography and all diagrams are in the source. There are no
external data, generated includes, shell escapes or network requests.

    latexmk -pdf -interaction=nonstopmode -halt-on-error FatPoints.tex

Alternatively run pdflatex -interaction=nonstopmode -halt-on-error
FatPoints.tex until references stabilize (normally three passes).
The PDF is produced in the same directory. The ancillary files do not
take part in the build.

Optional checks by section
--------------------------
The four scripts below can be run separately. Their combined output has
its own reference file, verification.txt. The standalone version runs
both the rational and modular checks of the four blocks and prints a
combined summary. From the root of the archive in a POSIX shell run

(
 python3 anc/check_section.py --enumerate &&
 python3 anc/check_variants.py --enumerate --rational &&
 python3 anc/check_compression.py &&
 python3 anc/check_matrices.py
) > actual.txt
diff -u anc/verification.txt actual.txt

These programs check finite calculations. The algebraic arguments and the
specifications of the matrices are given in the paper.

Guide to the checks
-------------------
* check_section.py. Sections 4-6. Counts of subspaces and exceptional
  branches, the 28 projectors, incidence spectra, dimensions of the
  homogeneous quotient, the low jets and the last obstruction.
  --enumerate adds a direct count by spanning triples.

* check_variants.py. Sections 7-9 and Appendix B. Graph counts,
  the four dualizing-module blocks, two bounds for fixed ambient
  curves and additional checks for the compression. Without --rational
  the four block ranks are computed modulo 1009. With --rational the
  script computes them over Q. --enumerate checks the counts directly
  on the subspace lattice. The proof in Appendix B gives the ranks
  without using the program.

* check_compression.py. Section 8 and Appendix C. This implements
  the two finite tests used in the proof of the third row of
  Theorem 1.1. It reconstructs the orbit system for z_a = y_a - y_1
  (163 by 156, rank 156 modulo 11). It enumerates the exceptional
  branches, checks the denominators and adds the two rows from
  Moebius inversion (2417 by 128, rank 127 modulo 10007 and 65537).
  Full column rank in the first test implies the upper bound. In the
  second, q is a known null vector, so rank at least 127 suffices
  for the matching lower bound.

  The alternative system in check_variants.py uses centered generators
  x_a = y_a - s/127. There are 156 orbits of f(x_a,b_L) and 15 of H_L.
  The sum over a of f(x_a,b_L) vanishes. The symmetric trilinear form
  with entries sum_cyclic f(x_a,y_b y_c) vanishes on U cubed. Its cubic
  polynomial is therefore divisible by the sum of the coordinates.
  Polarization writes the entries as h_ab + h_bc + h_ca with h symmetric
  (2 and 3 are invertible). This introduces 44 more orbits. The 207
  triple equations and 15 sum equations give a 222 by 215 system
  of rank 215 modulo 11. This provides a cross-check in other coordinates.
  The same program also checks the annihilator using a second subspace
  enumeration modulo 10007 for the rank calculation.

* check_matrices.py. Sections 10-13 and Appendix D. Small incidence
  determinants, two counts of the joint rank distribution, small
  exhaustive comparisons, the kernel layers, the exact difference,
  rectangular counts and both explicit equality examples. The large
  algebra is never stored in memory.

Theorems A and B have proofs independent of the programs. Appendix C
specifies the input to both tests for the compression so that another
implementation can reproduce them.
