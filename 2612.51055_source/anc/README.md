# A proof of the Gaitsgory–Raskin characteristic cycle identity in geometric Langlands for central quotients of $\mathrm{SL}_n$

**Steven Rayan** · University of Saskatchewan · Ancillary files for manuscript v21

[GitHub repository](https://github.com/StevenRayan/HitchinLanglands) · [Guide to the proofs and computations](VERIFICATION.md) · [Guide to the references](REFERENCES.md)

## The question

The global nilpotent cone records where the singular support of a Hecke eigensheaf can lie. Its scheme structure gives each irreducible component a multiplicity. Does the eigensheaf recover every one of those integers, even for a spectral parameter that cannot be deformed to the neutral component?

Let $C$ be a smooth connected projective complex curve of genus $g\ge 2$. Write $n=hk\ge 2$, take $G=\mathrm{SL}_n/\mu_h$ and let $H=\mathrm{SL}_n/\mu_k$ be its Langlands dual. The manuscript gives a proof that, for every irreducible $H$-local system $\sigma$ of any topological type, the full canonical Hecke eigensheaf satisfies

$$
\mathrm{CC}(\mathcal F_\sigma)=[\mathrm{Nilp}_G]
$$

over every connected component of $\mathrm{Bun}_G$ (Theorem 1.1). On the right, each coefficient is the length of the Hitchin zero fibre at the generic point of its component. On the left, it is the dimension of the normalised generic microstalk.

The proof starts with fields that have a single Jordan block over the function field of $C$. Hecke modifications give the coefficients of these components (§3). After comparison with a neutral parameter, cuspidality and a local index calculation determine the remaining coefficients, including the one at the zero section (§4). The proposed extension by critical localisation in Appendix B depends on Hypothesis B.4.

## A calculation to try

For $\mathrm{GL}_3$ in genus two and degree one, Table 1 gives a constant subregular component with label $\nu=2$. In (1.3) the parameters are $m=2$, $T=3$ and $k=\nu-(g-1)=1$. The four summands give

$$
M_{3,2}(2)=3^2(1+3+6+4)=126.
$$

Lean evaluates the expression in [example_lengths](lean/HitchinChecks_v13.lean#L229). Two calculations in the paper recover **126** without using (1.3).

* **Appendix A** works on an explicit curve. The [principal-parts computation](python/HitchinLanglands_cubic_v15.py) constructs the restricted determinant cubic, tests its obstruction equations and [compares all five coordinates](python/outputs/cubic_v15.txt) with interpolation up to the change of parameters in the paper.
* **Appendix D** counts nilpotent fields on a pencil of extensions. The [intersection computation](python/outputs/pencil_v15.txt) and [separate boundary counts](python/outputs/boundary_v15.txt) give 432 lower and 576 upper defects. The determinant has degree $-198$, giving $1008-198=810$ zeros. Before inserting the low coefficient, the relation is $m_5+4m_2=747$. The fixed-point calculation gives $m_5=243$.

## What the checks establish

The six Lean files contain **103 theorem declarations** including auxiliary lemmas. They cover integer flag inequalities, the binomial sum, a valuation formula, counts of words at arbitrary depth and recovery of the label from two counts under the stated hypotheses. The **24 Python scripts** in the main suite test formulas and examples over finite ranges. The [review notes and programs](review/README.md) include two optional Singular checks and seven earlier calculations.

**The characteristic cycle comparison in Theorem 1.1 and the geometric identification of the length in Theorem 1.2 remain outside Lean.** Section 1.5 explains why. The final section of the paper and the [verification guide](VERIFICATION.md) connect the mathematical statements to their hypotheses, source files and recorded evidence.

## Reproduce the results

Use a Unix shell in the directory containing this README. Keep the three subdirectories together when extracting the article source. The Lean and Python checks run independently.

### Lean proofs

Use Lean 4.19.0 with its standard library and Python 3. The [toolchain file](lean/lean-toolchain) selects this release for elan. With elan installed, run

```sh
elan toolchain install leanprover/lean4:v4.19.0
python3 lean/replay.py
```

If Lean 4.19.0 is already on the path, the second command suffices. To specify the executable directly, set `LEAN` to its absolute path. The [replay script](lean/replay.py) treats warnings as errors and checks the axiom dependencies of every theorem. The [recorded Linux run](lean/transcript.txt) ends with 103 declarations checked. No Mathlib installation is needed.

### Python computations

The recorded run used Python 3.12.16, SymPy 1.14.0 and mpmath 1.3.0. With Python 3.12, run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r python/requirements.txt
.venv/bin/python python/verify_python.py
```

Keep assertions enabled. The [verification script](python/verify_python.py) compares each computation's standard output byte for byte with its [saved output](python/outputs). The [recorded run](python/python-replay.txt) lists the corresponding SHA-256 hashes. The version suffixes on the scripts and Lean sources identify the files used for these checks. All manuscript references in the guide refer to v21.

### Integrity of the ancillary files

Run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS from this directory. The [manifest](SHA256SUMS) covers all files in the ancillary directory except the manifest itself. The arXiv submission stores the manuscript source one level above these files.
