Nonexistence of weakly lim Cohen–Macaulay sequences
Cristian Anghel and Filip Chindea

Run the following commands in the directory containing the main TeX file.
Use Python with assertions enabled. The first two checks use SymPy.
Our test used Python 3.12.16 and SymPy 1.14.0.

    python3 -I anc/check_polarizations.py
    python3 -I anc/supplement_certificates/verify_q6.py
    python3 -I anc/supplement_certificates/check_eigenspaces.py

The first script checks the intersection formulas in Sections 8.3 and 8.4
using the geometric data of Anghel [An1]. It verifies the first possible
exponents on the numerical rays of Proposition 8.9, including the dual
Hesse example at exponent 9, and compares them with the thresholds for integral
multiples. It checks the integer formulas by residue classes and tests
each family through exponent 10000. It also checks the signature formula
before Proposition 8.12 symbolically, the limiting slopes of Remark 8.13,
and the two rounding rules and genus bounds on sample arrangements.
The proofs of global generation, very ampleness and optimality on the
chosen rays are in the article.

The verifier for Supplement 2, Theorem 3.1, uses the two JSON files beside
it. Its expected output is recorded in verification_log.txt. In this log
and the certificate names, R, M_A and kappa(M_A) denote B, M_J and k(M_J)
in Supplement 2.

The independent check_eigenspaces.py uses only the Python standard
library. It checks the eigenspace dimensions by exact linear algebra,
including the t = -1 row, the four multiplication counts and the paths,
the Riemann–Roch polynomials and the first ten Hilbert numerator coefficients.
These tests concern the finite calculations. The geometric arguments and
vanishing for all larger twists are in the text.

Build the main paper by running pdflatex three times on Weak_lim_CM_II.tex.
Both supplements are supplied as PDF files in anc/, namely
Euler_defects_supplement.pdf and Examples_and_countertests.pdf. Neither
is needed to compile the main paper.

Appendix C of Supplement 1 gives an alternative proof of Lemma 6.4
of the main paper and compares the two split presentations.

SHA-256 digests of the computational files, with paths relative to anc/

3cfac149b0f9d7b4e2aaea12decdff357373a9f92256ecf03190acbba023a7c6  check_polarizations.py
794672401715189232c10f2860c910cb404a7d6e82d5ae1f6d8e7e5ee49bf3e1  supplement_certificates/check_eigenspaces.py
807057ffa03717a3f6a1d7b4fafc60e35d05e1fefc031f7e4a23bfcc2df0b834  supplement_certificates/q6_MA_Hall_certificate.json
448c1ce08638cfcf23de58c70dfe707a057f995f7324bafb0defbd461a9342f3  supplement_certificates/q6_MA_tropical_certificates.json
65949725773c5c9ba14ec834ee84e5314fbe4ec44fd6e56e18400ff17da31c4e  supplement_certificates/verification_log.txt
edad22d2b1d161b0cdf76eda62910b945a15bbe691a2ce296bdf957f1fdc2944  supplement_certificates/verify_q6.py
