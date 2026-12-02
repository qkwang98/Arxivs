# Type A2 at level five

`a2l5_newton_data.py` checks 208 stage-zero and 1040 stage-one facet
rows using exact supporting values and exposed-face rank computations.
`a2l5_cluster_mutations.py` checks 208 exact F-polynomials and replays
208 initial and 1036 stage-one cluster mutation paths. The other four stage-one rows are not cluster mutation certificates.

```
python a2l5_newton_data.py --verify-n0 --verify-n1
python a2l5_cluster_mutations.py --verify
```

To separately check completeness of the listed facet inequalities,
run the exact outer-vertex traversals (which may be computationally expensive):

```
python a2l5_newton_data.py --exhaust-n0 --fresh
python a2l5_newton_data.py --exhaust-n1 --fresh
```

The traversal's starting point is obtained numerically and then
converted to an exact rational vertex before traversal proceeds.

## Highest l-weights and boundedness

The mutation verification command independently propagates the highest l-weights
using the full ice exchange matrix, compares them with the minimal dominant
representatives m(g), and checks the minimal frozen corrections. Recorded
residual monomials are checked by the formula for m(g); this does not certify
noncluster status or primeness of the residuals.

The exhaustion commands certify boundedness by deriving finite rational
coordinate bounds from the recorded inequalities.
