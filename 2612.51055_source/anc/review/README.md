# Independent computational checks

The author supplied programs from two reviews by Claude-Fable-5.2. This directory and the three linked files preserve the source programs. The second review examined the earlier manuscript and a separate response to the first review. In the revised paper the response's Section 2 is now part of §3, Section 3 is in Appendix A, and its Appendix A and Section 4 are in Appendix D. The new calculation of the restricted cubic in §A.5, the argument in §7.5 and the finite-word Lean module postdate the second review.

## Five second-review programs

All five reproduced the supplied outputs byte for byte with Python 3.12.16 and SymPy 1.14.0. The [record of the run](second-review-log.txt) gives the hashes under the original names. The first three programs are part of the main verification suite under the names below.

| Original | Program and output | What it checks |
| --- | --- | --- |
| pencil_counts.py | [Boundary](../python/HitchinLanglands_boundary_v15.py) · [Output](../python/outputs/boundary_v15.txt) | The determinant degree, 432 lower defects, 576 upper defects and the residual degree |
| defect_local_models.py | [Defects](../python/HitchinLanglands_defects_v15.py) · [Output](../python/outputs/defects_v15.txt) | Local splittings and their polar terms |
| curve_checks.py | [Divisors](../python/HitchinLanglands_divisors_v15.py) · [Output](../python/outputs/divisors_v15.txt) | Discriminants, determinant coefficients and colengths of ordinary powers |
| model_length.py | [Local models](model_length.py) · [Output](outputs/model_length.txt) | Synthetic examples with fixed quadratic terms and lengths 126 and 127 over the field of 32003 elements |
| hilbert_chart.py | [Cyclic charts](hilbert_chart.py) · [Output](outputs/hilbert_chart.txt) | The two local lengths for all 27 pairs with rank 2 through 7 and part size 1 through the rank |

The final two programs use Singular. To repeat them from the directory containing the lean, python and review folders, with Singular installed, run

```sh
python3 review/model_length.py "$(command -v Singular)"
python3 review/hilbert_chart.py "$(command -v Singular)"
```

The recorded runs used Singular 4.4.1 from the wheel for passagemath-singular 10.8.16. These two checks are optional and run separately from the main suite. The geometric cubic in Appendix A is computed in [a dedicated script](../python/HitchinLanglands_cubic_v15.py). The pole orders, genericity in the extension pencil and characteristic cycle arguments require the proofs in the text.

## Seven first-review programs

The earlier [source files](first_review) arrived without reference transcripts. The [outputs](first_review/outputs) and [hashes](first-review-log.txt) record a new run. These seven programs ran without reported failures. To repeat them from that same directory with the Python dependencies installed, run

```sh
for file in review/first_review/*.py
do
  python3 "$file" || exit 1
done
```
