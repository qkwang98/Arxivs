# Parameter degrees for binary forms and the minimal lists for octavics

## Source layout

Download and extract the complete arXiv source archive. Keep the TeX
files in the root and all ancillary files in the anc/ subdirectory.
The verifier reads identities.tex and classification.tex from the
parent directory. Downloading the Python files alone will not suffice.

To typeset the paper, run pdflatex main.tex three times in the root.
Typesetting is optional for the checks. For all commands below, first
change to the directory containing this README.

    cd anc

## Verification

Run Python 3.10 or newer with assertions enabled. The main check
requires only the standard library.

    python -B verify_all.py

The driver compares five JSON outputs and parses the printed
coefficients, eleven lists and eight reductions from the TeX files.
The final line on success is

    TeX OK: 42 coefficients, 11 minimal lists, 8 reductions

To run individual checks, use the following commands.

    python -B check_binary.py
    python -B check_interpolation.py
    python -B exact.py
    python -B cuts.py
    python -B minimal.py

The first two are stress tests, not proofs of the general theorems.
Expected outputs are binary-checks.json and interpolation-checks.json.
Section 2 and Example 3.1 require no computation.

For Section 3 the primary verifier exact.py uses relations.json. It
recomputes the transvectants at 119 integral forms, checks ranks modulo
100003 against the character formula and checks all five matrix-vector
products over the integers. It checks the exceptional parameter examples
and the support reduction. Compare exact-checks.json. The rank argument,
the remaining dimension bounds and completeness proofs are in the paper.
The classical generation bound is an external theorem. No coefficients
of relations are taken from published tables.

Optional rediscovery of the vectors uses SymPy 1.14.0 and reads the
certificate only to compare the result. A different choice of kernel
basis in another version may give different valid relations.

    python -B regenerate.py

The earlier route in cuts.py and octic.py is a supplementary modular
check using 1009 and 10007. Compare cuts.json. The proof does not
use modular reconstruction of coefficients. For a further prime run

    python -B -c "from cuts import check; print(check(65537))"

The two searches in minimal.py use different finite reductions sharing
the mathematical criterion. One uses compressed monoid rows, the other
only low-degree restrictions and divisor assignments. They compare
all 8008 small submultisets for extendibility and remaining demands.
The thirteen historical lists are explicit comparison inputs. The output
minimal.json also gives additive witnesses for the eight demotions.

## Optional additional checks

Run these commands from anc/ with assertions enabled.

    python -B independent/check_complex.py
    python -B independent/check_cuts.py
    python -B independent/check_lists.py

Of these three scripts, only check_cuts needs SymPy (tested with 1.14.0). The scripts do not
import the main verification code. Their outputs are saved in independent/
under matching .txt names. The complex test evaluates the bracket products
over the Eisenstein integers for seven configurations, including repetitions.
It compares all surviving terms after padding. The other scripts check the
integer identities in a different basis, compute the 23 codimensions over
the rationals and reconstruct minimal lists by fixing five entries. They
share mathematical inputs, including the supplied relations and the degree
conditions. The computational checks do not replace the general proofs.

The large-degree assertion is for fixed order. The optimal asymptotic
cutoff and BDP Conjecture 3.6 remain open in this work.
