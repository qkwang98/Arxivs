# Elementary Proof of Nagata's Inequality in Arbitrary Characteristic (v20)

This archive contains complete Lean 4 formalization (`lean/PaperLib.lean` and `lean/PaperLib/AlgebraicGeometry/Nagata/*.lean`, 9 Nagata modules totaling 8,059 lines) together with pinned toolchain/manifest files and a captured verification transcript.

## Contents

- `lean/PaperLib.lean`: Empty root module (`module`) required for the default `lake build` target (`PaperLib`).
- `lean/PaperLib/AlgebraicGeometry/Nagata/`:
  - `Section2.lean` (1,183 lines)
  - `Lemma2_1.lean` (575 lines)
  - `Section3.lean` (741 lines)
  - `Section3_2.lean` (1,254 lines)
  - `TruncRing.lean` (873 lines)
  - `Section4.lean` (626 lines)
  - `ProjPlane.lean` (769 lines)
  - `Step3.lean` (1,246 lines)
  - `Seshadri.lean` (792 lines)
- `lean/CheckAxioms.lean`: Runnable script printing axioms for all 46 theorems in Table 2 plus 2 auxiliary statements (48 reports total).
- `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`: Pinned Lean `v4.36.0`, Mathlib `v4.36.0`, and TauCeti (`d91980b`) environment.
- `lean/verification_transcript.txt`: Exact captured output of `lake build PaperLib.AlgebraicGeometry.Nagata.Seshadri`, individual `lake env leanchecker` replay on all 9 modules, `lake env lean CheckAxioms.lean`, and bare `lake build` from the standalone `lean/` directory.

## Verification Summary

- Default `lake build` (from standalone `lean/` with `PaperLib.lean`): `EXIT_CODE=0`
- `lake build PaperLib.AlgebraicGeometry.Nagata.Seshadri`: `EXIT_CODE=0`
- Individual `lake env leanchecker` replays (all 9 modules): `EXIT_CODE=0` each
- `CheckAxioms.lean`: 48/48 reports list only `[propext, Classical.choice, Quot.sound]`; 0 `sorry` across all modules
