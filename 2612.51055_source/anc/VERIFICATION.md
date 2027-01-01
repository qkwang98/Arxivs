# Guide to the proofs and computations

[Reproduction instructions](README.md#reproduce-the-results) · [Lean transcript](lean/transcript.txt) · [Python results](python/python-replay.txt)

The tables below give entry points into the code for a reader checking a particular statement. Section 1.5 explains the scope of the formalisation. The final section of the manuscript summarises the mathematical arguments and computations covered here.

## What the geometric proof requires

**Theorem 1.1.** The Lean files give discrete arguments used in §§3–4. The geometric proof also requires the canonical eigensheaf on the moduli stack, the Hecke correspondences, the comparison on smooth charts and the microlocal index pairing. The files do not define these objects or introduce the required geometric theorems as axioms.

**Theorem 1.2.** The calculation for positive $k$ passes from the length of a local ring to an ideal multiplicity, then to a volume, then to a finite sum. Lean checks the arithmetic of the inequalities and the polynomial simplification after integration. The local equations, control of cancellation, reduction of ideals, lattice limit and integration all require arguments in the manuscript. Likewise, the count formulas in Theorem 9.4 require a good integral model and a proof that the order conditions on that model agree with the finite count.

## Lean proofs

The [replay script](lean/replay.py) checks 9 declarations in [GapChecks](lean/GapChecks_v13.lean), 42 in [HitchinChecks](lean/HitchinChecks_v13.lean), 9 in [CountChecks](lean/CountChecks_v13.lean), 22 in [CountDepth](lean/CountDepth.lean), 5 in [PaperFormulas](lean/PaperFormulas.lean) and 16 in [WordCounts](lean/WordCounts.lean). The total of 103 includes auxiliary lemmas. See the [Lean instructions](lean/README.md) for the build and axiom check.

### Kernel flags

| Paper | Entry points in Lean | Hypotheses and conclusion |
| --- | --- | --- |
| Lemma 4.6, boundary terms | [`from_kernel_degrees`](lean/GapChecks_v13.lean#L163), [`telescope_D`](lean/GapChecks_v13.lean#L36), [`telescope_W`](lean/GapChecks_v13.lean#L47) | Translate $b<j<L$ to an interval with $L-b-1$ interior positions. The degree differences give the boundary terms of the ordinary and weighted sums. |
| Lemma 4.6, order of specialisations | [`Interval`](lean/GapChecks_v13.lean#L60), [`empty_gap`](lean/GapChecks_v13.lean#L107), [`triangular`](lean/GapChecks_v13.lean#L130), [`tied_losses`](lean/GapChecks_v13.lean#L144) | Under the endpoint signs and the torsion estimate, a linked list of intervals either moves earlier in the order or ties with zero boundary losses. The geometric origin of the estimate is in §4. |
| Lemmas 3.3 and 4.6, local losses | [`plateau`](lean/HitchinChecks_v13.lean#L252) | The nonnegative integer losses vanish given zero endpoints, total defect at most one and the stated second-difference bounds. This implication is separate from the extension of the geometric flag. |

### Subregular multiplicities

Here $k=\nu-(g-1)$ is the shifted label in (1.3). Set $m=n-1$ and $T=2m(g-1)-1$. The code uses `t` for $T$, [`bin`](lean/HitchinChecks_v13.lean#L19) for the Pascal row extended by zero and [`F m t k`](lean/HitchinChecks_v13.lean#L73) for $f_k$. The argument of [`numericalM n g k`](lean/HitchinChecks_v13.lean#L226) is $k$ rather than $\nu$. It includes the factor $n^g$.

| Paper | Entry points in Lean | Hypotheses and conclusion |
| --- | --- | --- |
| Lemma 9.1 | [`allocate`](lean/HitchinChecks_v13.lean#L210), [`scaled_bounds`](lean/HitchinChecks_v13.lean#L215) | Equivalence of the integer allocation bounds with the scaled inequalities. Natural subtraction truncates at zero. In the scaled bounds $d=n-2$ and $R=na$. |
| Theorem 1.2, (1.3) and §9.1 | [`explicit_sum`](lean/HitchinChecks_v13.lean#L75), [`section_poly`](lean/HitchinChecks_v13.lean#L439), [`multiplicity_expression`](lean/HitchinChecks_v13.lean#L472) | Pascal iteration gives the binomial sum. For $1\le k\le (n-1)(g-1)$, the two section polynomials after integration combine to give $n^g f_k$ after cancellation. |
| Proposition 9.3 and (9.3) | [`reflection`](lean/HitchinChecks_v13.lean#L86), [`recurrence`](lean/HitchinChecks_v13.lean#L120), [`strict_convexity`](lean/HitchinChecks_v13.lean#L139), [`unique_minimum`](lean/HitchinChecks_v13.lean#L168) | For $m\ge 2$, the sequence is strictly convex. For $T=2H-1$ the unique minimum over integer labels is at $H$. The extremum over increasing Boolean gradings uses Erdős's theorem in §9.2. |
| Low labels and examples | [`low`](lean/HitchinChecks_v13.lean#L183), [`first_wall`](lean/HitchinChecks_v13.lean#L196), [`example_lengths`](lean/HitchinChecks_v13.lean#L229) | Specialisations at $k\le 0$ and $k=1$, and evaluations of the expression at five inputs giving 126, 90, 243, 1,920 and 29,538. |
| §9.6, rank three | [`second_wall`](lean/HitchinChecks_v13.lean#L302), [`rank_three_valuation`](lean/HitchinChecks_v13.lean#L354) | At $k=2$, for every $g\ge 2$ and $r\ge 0$, the expression $M_{3,g}(g+1)$ is divisible by $3^{g+r}$ precisely when $8g-3$ is divisible by $3^r$. |

### From finite words to equation (9.4)

* [PaperFormulas](lean/PaperFormulas.lean) gives the full right side of (1.3) in `equation_1_3` for the original input $\nu$, using $k=\nu-(g-1)$ internally.
* [WordCounts](lean/WordCounts.lean) enumerates words on $q^j$ letters. The statements `mem_words` and `words_nodup` verify completeness and uniqueness. The theorem `order_card` proves the first nonzero index has weight $(q^j-1)q^{j(a-i-1)}$ for $i<a$ and one at $i=a$.
* The theorem `word_depth_identity` counts admissible quadruples of words, using `depth_identity` in [CountDepth](lean/CountDepth.lean) to obtain (9.4) after multiplying by $q^{Na}$. Its assumptions are $q\ge 2$, $a\ge1$ and $n\ge3$. Each of the two private blocks appears even when their sizes agree. Sizes may be zero. The theorem uses no residue ring.
* In [PaperFormulas](lean/PaperFormulas.lean), `count_hypotheses` specialises to $r=T-k$, $s=k-1$ for $1\le k\le(n-1)(g-1)$. The theorem `identify_from_orders` links depths two and three to uniqueness among the admissible labels. A formal argument on a valuation ring relating digits to orders, an identification with the actual ideals and the comparison of characteristic cycles are outside these modules.

### Recovery from counts

[`MatchesCounts`](lean/CountChecks_v13.lean#L53) records the orientation bound and the formulas needed for $C_2$ and $C_3$ in Theorem 9.4. For negative $k$ only $C_2$ is used. Given those conditions, [`recover_at_rank_genus`](lean/CountChecks_v13.lean#L95) proves uniqueness of $k$ with $n\ge3$, $g\ge2$ and $q\ge2$ fixed. The [collision with varying residue cardinality](lean/CountChecks_v13.lean#L112) uses $n=4$, $g=3$ and two distinct values of $q$. Recovery of further parameters using $C_4$ is outside these proofs.

## Finite Python checks

The references identify the formulas and examples tested in manuscript version 21. Each output records a finite computation. These tests do not establish the general theorems or their geometric hypotheses. Keep the scripts together for local imports and run Python with assertions enabled.

| Script | Manuscript references | Scope | Output |
| --- | --- | --- | --- |
| [arithmetic_v4](python/HitchinLanglands_arithmetic_v4.py) | (2.5), Prop. 2.4, §9.1, Thm. 12.3, Cor. 12.5, Thm. 13.1(i) | Tests the gcd recursion on 32,895 rank–residue pairs through rank 256, divisor comparisons, rank-three slopes, duality and self-dual volumes. | [Log](python/outputs/arithmetic_v4.txt) |
| [flags_v4](python/HitchinLanglands_flags_v4.py) | Lemma 3.3, §§4.3–4.4, Lemma 4.6 | Checks split strings for 7,336 partitions in ranks 2–24, then tests gap and plateau conditions on 349,524 gap vectors and 87,381 local vectors. | [Log](python/outputs/flags_v4.txt) |
| [smith_v4](python/HitchinLanglands_smith_v4.py) | §§4.3–4.4, Lemma 4.6 | Computes Smith forms over $\mathbb{Q}[t]$ for 617 truncated powers across 270 partitions in the split model with disjoint defects. | [Log](python/outputs/smith_v4.txt) |
| [local_v10](python/HitchinLanglands_local_v10.py) | Cor. 4.12, Cor. C.3, Prop. C.5 | Checks 6,037 prime-power flag lists with up to four defects, rotation counts, the rank-six discriminant exponents 42 and 102, and unit cubes modulo 9, 27 and 81. | [Log](python/outputs/local_v10.txt) |
| [frames_v4](python/HitchinLanglands_frames_v4.py) | Lemma 7.1, (7.1)–(7.4) | Checks characteristic polynomials, first-order variation and divisibility for 1,520 companion frames in ranks 3–21 modulo $1009^{m+2}$ with a fixed seed. | [Log](python/outputs/frames_v4.txt) |
| [check_v4](python/HitchinLanglands_check_v4.py) | Thms. 1.2–1.3, Lemma 9.1, §9.1, §§10, 12, Thm. 13.1(i) | Tests allocations, monomial colengths, volume and degree formulas, first-wall series, orientations and full-flag gcds. The rank-four genus-two example gives colengths 72 and 69 and multiplicity 1,920. | [Log](python/outputs/check_v4.txt) |
| [crosscheck_v9](python/HitchinLanglands_crosscheck_v9.py) | §9.1, §10, Appendix A | Recovers 30 volumes by finite differences of lattice counts and computes the obstruction Hilbert function using a Gröbner basis over the rationals. | [Log](python/outputs/crosscheck_v9.txt) |
| [counts_v7](python/HitchinLanglands_counts_v7.py) | Prop. 9.3, Thms. 14.1–14.2, Lemma 14.3 | Compares 1,960 subregular recurrence values and checks strict and weak degree lists, subset counts, mixed-radix witnesses and Gaussian gcd specialisations. | [Log](python/outputs/counts_v7.txt) |
| [density_v10](python/HitchinLanglands_density_v10.py) | Thms. 9.4, 9.6 | Enumerates orders for 14,028 congruence counts on the monomial slice and checks parameter recovery and reduced denominators in 360 cases. | [Log](python/outputs/density_v10.txt) |
| [monodromy_v10](python/HitchinLanglands_monodromy_v10.py) | Thm. 9.7 | Uses finite differences of lattice counts to check 345 facet degrees including repetitions and 120 sheet totals. The tests concern the numerical cycle data. | [Log](python/outputs/monodromy_v10.txt) |
| [wall_v10](python/HitchinLanglands_wall_v10.py) | Thm. 9.9, Cor. 9.10, Prop. 9.11 | Compares 2,250 binomial sums with integral polynomials and checks Hensel lifts, residue counts, squarefreeness via auxiliary primes and the rank-three second wall for genera 2–100. | [Log](python/outputs/wall_v10.txt) |
| [marked_v10](python/HitchinLanglands_marked_v10.py) | Thm. 13.2, Cor. 13.3 | Assumes the orbit description and enumerates 30,522 families of orbit partitions to test minimum degrees for given valuations and intermediate indices. | [Log](python/outputs/marked_v10.txt) |
| [schur_v9](python/HitchinLanglands_schur_v9.py) | Cor. 14.4, (14.8) | Checks 455 rectangular Schur ideals in ranks 1–7 and widths 1–5 using Weyl specialisation and integral Hermite forms. | [Log](python/outputs/schur_v9.txt) |
| [flaglimits_v10](python/HitchinLanglands_flaglimits_v10.py) | Thm. 14.5, Cors. 14.6–14.7 | Tests 15,640 strict and weak bounds, limit congruences, 1,299 first discrepancies modulo prime powers and quadratic rank congruences. | [Log](python/outputs/flaglimits_v10.txt) |
| [independent_v13](python/HitchinLanglands_independent_v13.py) | Thms. 9.4, 14.1, 14.5, Cor. 14.6 | Independently compares 462 strict and weak degree lists, 57 genus-two point counts on $J$ and 1,130 first discrepancies under the unit hypothesis. | [Log](python/outputs/independent_v13.txt) |
| [jets_v4](python/HitchinLanglands_jets_v4.py) | Appendix A, (A.1), (12.3) | Computes lengths 108 for the homogeneous obstruction quotient and 126 for the five-variable polynomial representative by rational elimination. Higher jets lie outside this calculation. | [Log](python/outputs/jets_v4.txt) |
| [opers_v7](python/HitchinLanglands_opers_v7.py) | Lemma C.2, Cor. C.3, Props. C.6–C.7, §C.6 | Tests block operators on 2,100 Laurent monomials, monic factorisations, rotations, cubic and matrix examples and first-wall invariant counts. | [Log](python/outputs/opers_v7.txt) |
| [curve_v15](python/HitchinLanglands_curve_v15.py) | Appendix A | Checks the discriminant, the two length bounds numerically and counts for ordinary powers of the monomial ideal. | [Log](python/outputs/curve_v15.txt) |
| [divisors_v15](python/HitchinLanglands_divisors_v15.py) | Appendix A | Recomputes the determinant expansion, special pencil members, discriminants and monomial colengths. | [Log](python/outputs/divisors_v15.txt) |
| [cubic_v15](python/HitchinLanglands_cubic_v15.py) | §§A.5–A.6 | Computes five coordinates by principal parts, checks rank 286 modulo 32003 and compares with interpolation over the rationals. | [Log](python/outputs/cubic_v15.txt) |
| [pencil_v15](python/HitchinLanglands_pencil_v15.py) | Appendix D | Evaluates the intersection formulas assuming the geometric incidence descriptions and pole orders. | [Log](python/outputs/pencil_v15.txt) |
| [boundary_v15](python/HitchinLanglands_boundary_v15.py) | Appendix D | Independently evaluates the boundary contributions 432 and 576, the incidence degrees and the residual equation. | [Log](python/outputs/boundary_v15.txt) |
| [defects_v15](python/HitchinLanglands_defects_v15.py) | §D.3 | Computes the local splitting identities for lower and upper defects. | [Log](python/outputs/defects_v15.txt) |
| [minors_v15](python/HitchinLanglands_minors_v15.py) | §7.5 | Checks 210 deformations and frame changes in ranks 3–7 over residue rings at 2, 5 and 101. | [Log](python/outputs/minors_v15.txt) |

See [the review directory](review/README.md) for provenance and the optional Singular tests. Neither the synthetic ideals nor the numerical intersection checks independently establish the geometric hypotheses.
