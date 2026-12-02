FINITE ADE REPRODUCIBILITY PACKAGE
=================================
Four Python files only. The auxiliary height-function, tropical, exporter,
sweep and saved-data verification modules have been integrated into
finite_ADE_newton_data_any_height_function.py. No extra Python files are needed.

Requirements: Python 3, numpy, sympy, networkx.
    python -m pip install numpy sympy networkx
SageMath is needed only for the optional --example polyhedron demonstration.
Run all commands below in this directory (finite_ADE/).

1. ARBITRARY HEIGHT FUNCTIONS

    python finite_ADE_cluster_mutations_any_height_function.py --case A3_l2 --xi=-5,-4,-5 --out-dir generated --verify
    python finite_ADE_newton_data_any_height_function.py --case A3_l2 --xi=-5,-4,-5 --method full --out-dir generated --verify-paths

The results are written to generated/A3_l2/xi_m5_m4_m5/.
Expected: 42 variables, stage sizes [15, 26, 38, 42, 42], d0=3.
The height values are absolute and entered in increasing vertex-label order.
For type E, the edges are 1--3, 3--4, 2--4, 4--5, 5--6, etc.
For type D, the chain is 1--2--...--(n-2) with leaves n-1 and n at n-2.

To regenerate the numerical recursion for all 490 normalized height functions
in the thirteen cases A2_l2, A2_l3, A2_l4, A3_l2, A4_l2,
D4_l1, D5_l1, D6_l1, D7_l1, D8_l1, E6_l1, E7_l1, E8_l1:

    python finite_ADE_newton_data_any_height_function.py --sweep --all --workers 4 --out-dir all_height_exact

Each orientation is saved with its stage membership, exact tropical mutation
events and metadata. The calculation uses exact exposed-face dimensions, not
floating point approximation. The --method tropical mode does not expand all
F-polynomials. The --method full mode computes the full polynomial data for a
specified height. Uniform shifts of xi preserve the stage data but shift the
spectral indices of the highest l-weights.

Optional: after running the sweep, independently regenerate and check its saved
records with --verify-saved --out-dir all_height_exact --workers 4.
Optional: --full-sweep --case A2_l2 --out-dir all_heights --verify-replay
uses the full F-polynomial method for all normalized heights of one case.
Full sweeps for the largest cases can be expensive.

2. FIXED HEIGHT FUNCTIONS

    python finite_ADE_newton_data.py --self-test
    python finite_ADE_newton_data.py --paper-data-dir data
    python finite_ADE_cluster_mutations.py --verify-all

The first command runs three exact regression tests. The second regenerates
13 complete CSV files from the initial seeds, including mutation certificates,
and writes data/fixed_height_results.txt. The third replays every stored
mutation path, checking the recorded g-vector and terminal column. The package
already includes the 13 regenerated CSV files, so --verify-all may also be
run directly without regenerating the tables. If only the four Python files
are copied, run --paper-data-dir data before --verify-all.

The fixed-height regeneration now uses the shared exact sparse-polynomial
engine and a deterministic discovery walk. Mutation paths can differ from
older breadth-first paths; all recorded paths are checked. All 786 g-vectors,
F-polynomials, highest l-weights and recursive-stage memberships were checked
against the original supplied tables and are unchanged.

3. SCOPE

The numerical checks use the finite-type cluster-variable counts and the
representation-theoretic identifications assumed in the manuscript. They do
not by themselves prove the representation-theoretic identifications. The
490-orientation sweep concerns the thirteen stated cases, including all 248
normalized orientations for D4,...,D8 at level one. These D-type cases were
also checked against full F-polynomial stage memberships and exact mutation
path replay. The finite computations do not constitute a proof for arbitrary
D_n. Fixed-height examples are included for all thirteen cases.
