# Recursive Newton polytopes: computational supplement

The directories `finite_ADE/`, `D4_l2/`, and `A2_l5/` contain the
F-polynomial, Newton-polytope, and cluster-mutation data and programs used
in the paper. Each command below is to be run from the corresponding
subdirectory. Preserve the internal `data/` directories.

Requirements: Python 3, `numpy`, `sympy`, `scipy`, and `networkx`.

## Finite cluster type

From `finite_ADE/`, the following command verifies the recursion for all
490 height functions, up to a common additive constant, in the thirteen
cases listed in the paper. It uses exact tropical mutations and exposed-face
dimension tests without expanding the full F-polynomials.

```bash
python finite_ADE_newton_data_any_height_function.py \
  --sweep --all --workers 4 --out-dir all_height_exact
```

For example, the full data for (A3, 2) with height function (-5, -4, -5)
can be generated and checked by running:

```bash
python finite_ADE_cluster_mutations_any_height_function.py \
  --case A3_l2 --xi=-5,-4,-5 --out-dir generated --verify
python finite_ADE_newton_data_any_height_function.py \
  --case A3_l2 --xi=-5,-4,-5 --method full \
  --out-dir generated --verify-paths
```

For the fixed-height examples, run:

```bash
python finite_ADE_newton_data.py --self-test
python finite_ADE_cluster_mutations.py --verify-all
```

The first command runs regression tests; the second replays the recorded
mutation sequences. To regenerate the thirteen combined CSV tables,
including mutation sequences, from the initial seeds, run:

```bash
python finite_ADE_newton_data.py --paper-data-dir data
```

The TXT files record the recursion results. See `finite_ADE/README.txt`
for the available options and file formats.

## Type D4 at level two

From `D4_l2/`, run:

```bash
python d4_l2_newton_data.py --verify-n0 --verify-n1
python d4_l2_cluster_mutations.py --verify
python d4_l2_newton_data.py --exhaust-n0
python d4_l2_newton_data.py --exhaust-n1
```

## Type A2 at level five

From `A2_l5/`, run:

```bash
python a2l5_newton_data.py --verify-n0 --verify-n1
python a2l5_cluster_mutations.py --verify
python a2l5_newton_data.py --exhaust-n0 --fresh
python a2l5_newton_data.py --exhaust-n1 --fresh
```

In each of these two cases, the first command checks supporting values and
exposed-face ranks. The second checks the recorded mutation certificates,
including the highest l-weights and their agreement with the minimal
dominant monomials m(g). The exhaustion commands check boundedness, vertex
completeness and the support-function identities. In type A2, the vertices
are enumerated by exact traversal; in type D4, numerical candidates are
verified exactly and completeness is certified by normal-cone coverage.
The exhaustion computations can be expensive, particularly in type A2.

See the README.md files in the respective directories for further details.
