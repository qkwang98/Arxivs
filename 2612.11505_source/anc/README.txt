Appendix A. Exact Ext polynomial for gl(4|2)

For s=(-2,0,0,-1|-2,-1) and f=(1,0,0,0|0,1), Q_{s,f}(q)=-q^5
and p_{s,f}(q)=Q_{s,f}(-q)=q^5. This computation gives the single
seed used by the translation argument for the two-parameter family.

Run from the directory containing main.tex
    python3 anc/reproduce.py
or, if the article is elsewhere,
    python3 reproduce.py --tex /path/to/article.tex
Python 3 and its standard library suffice. The script works in a temporary
directory. It checks the distributed certificate without overwriting it.

The inputs in seed_dag.reconstructed.json record the 65 complete canonical
rows of the nonterminal reachable labels and the 66 entries of the target
column Q_{u,f}, including Q_{f,f}=1. Each row consists of labels and their
sparse integer polynomials D_{u,v}; the whole set has 1,814 row/label entries.
The full 66-by-66 inverse matrix is computed by check_seed.py during the run.

reconstruct.py and kl_exact.py implement canonical-row reconstruction, the
signed-prefix order and the inverse-column recurrence. The output must match
the submitted JSON byte for byte. check_seed.py uses independent polynomial
arithmetic and exact elimination to test both matrix products, the saved
column, interval closure, reachability and the eleven terms in main.tex.

The same signed-prefix sums for the two endpoints at the thresholds -2 and
2 force every intermediate coordinate to lie in [-2,1]. Exhausting the
4^6 tuples in this alphabet gives exactly the 66 stored labels.

check_canonical.py independently constructs the canonical rows using the
bumping and bar-correction algorithm in J. Brundan, "Representations of the
general linear Lie superalgebra in the BGG category O", §3, especially
Lemma 3.1 and Example 3.3.
    https://pages.uoregon.edu/brundan/papers/superofont.pdf
This implementation bumps the dual side first and applies ordinary Chevalley
operators repeatedly, dividing exactly by the quantum factorial. It makes
no alphabet truncation. For this input it constructs 272 canonical vectors
and agrees on all 65 complete rows, including every exponent and coefficient.
This is a second implementation of the same mathematical algorithm.

Optional GAP comparison: obtain Brundan's published program at
    https://pages.uoregon.edu/brundan/papers/supero.gap
Then run, with GAP 4 on PATH,
    python3 anc/reproduce.py --gap-source /path/to/supero.gap
gap_historical.json and gap_historical.txt record the archived GAP 4.15.1
comparison. Supplying --gap-source runs a new row-by-row comparison. The
driver checks the source hash against the archived hash before running GAP.

Basis convention: b_u = sum_v D_{u,v}(q) v_v and
v_u = sum_v p_{u,v}(-q) b_v. The Ext interpretation is justified by the
graded highest-weight results cited in the article. The calculation supplies
one finite coefficient. The subsequent propagation uses the manuscript proof.
