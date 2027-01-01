# Lean 4 proofs

[Proof guide](../VERIFICATION.md#lean-proofs) · [Toolchain](lean-toolchain) · [Recorded output](transcript.txt)

From the directory containing the lean, python and review folders, with Lean 4.19.0 available through elan or on the path, run

```sh
python3 lean/replay.py
```

The [wrapper](replay.py) uses the Python standard library. It prints the Lean version and source hashes, runs each file with warnings treated as errors and matches every theorem to a `#print axioms` report. It exits with an error for any dependency outside `propext`, `Quot.sound` and `Classical.choice`. A local increase of the exponentiation threshold in [CountChecks](CountChecks_v13.lean#L109) allows evaluation at exponent 420.

To inspect a single proof file, run any of these commands from this directory.

```sh
lean -DwarningAsError=true GapChecks_v13.lean
lean -DwarningAsError=true HitchinChecks_v13.lean
lean -DwarningAsError=true CountChecks_v13.lean
```

The three commands above inspect the original arithmetic proofs separately. Use the replay script to build all six modules in dependency order. It writes compiled objects to a temporary directory. The transcript records 9, 42 and 9 declarations in these three modules, 22 in [CountDepth](CountDepth.lean), 5 in [PaperFormulas](PaperFormulas.lean) and 16 in [WordCounts](WordCounts.lean). These modules require only the standard library and each other. The platform string in the version line can differ across installations. The formalisation covers the discrete statements in the guide. Section 1.5 of the paper describes the geometric inputs.
