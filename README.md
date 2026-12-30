# Binary determinants under a total budget of ones

[Four-page manuscript](paper/sparse-determinants.pdf) · [LaTeX](paper/sparse-determinants.tex) · [Lean statements](checks/statements.txt) · [Proof guide](REVIEW.md) · [中文复核说明](中文复核说明.md)

The [main theorem](SparseDet/Paper.lean) bounds the absolute determinant of a binary matrix of order $n$ whose entries sum to at most $rn$. For every **real** $r\ge3$, with $v=r^2-r+1$, the bound is

$$
|\det C| \le \left(r(r-1)^{(v-1)/2}\right)^{n/v}.
$$

There is no upper bound on an individual row or column sum. The project proves the stronger tangent inequality, the equality characterization by isolated incidence designs, stability for each integer density and a [strict gap for inverse denominators](SparseDet/Denominator.lean).

A [finite-field construction](SparseDet/Sharpness.lean) realizes the bound on every multiple of a plane size. For instance the maximum at order 614 with at most 11,052 ones is exactly $(18\cdot17^{153})^2$.

## Reproduce the checks

Use the pinned Lean 4.37.1 toolchain and Mathlib revision in the manifest. From a fresh checkout, download the library cache and build the project.

```sh
lake exe cache get Mathlib.Analysis.Matrix.Spectrum Mathlib.Analysis.Matrix.PosDef Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Algebra.Field.ZMod Mathlib.Tactic
lake build SparseDet
lake env lean -DwarningAsError=true Audit.lean
```

The [audit](Audit.lean) prints nine statements and their transitive axiom dependencies. Each uses only `propext`, `Classical.choice` and `Quot.sound`. The [local verification record](checks/replay.json) includes the source hashes, expected and observed axioms, export digest and the outcome of each replay.

To repeat the export and kernel checks on trusted sources, use Python 3.10 or newer. No additional Python packages are needed.

```sh
lake env python -B checks/kernel_replay.py --all --report scratch/local-replay.json
```

The script first checks build freshness and the recorded statements. It exports the named proofs together with their dependencies and runs Lean, Lean paranoid, Nanoda, Con-Ron, Con-Leche and Lean4Lean sequentially. The export is temporary. Omit `--all` for the default Lean kernel alone. These are local checks of one proof export. They do not involve an external proof registry or a sandboxed third-party certification.

For a lightweight independent calculation, `python -B checks/sparse_probe.py` verifies twelve finite examples with exact rational arithmetic and enclosures for logarithms. The formal proof does not depend on these tests.

## Status

Public research draft for independent review. The [verified snapshot](https://github.com/zmddyg/sparse-determinants/tree/397cdf63c1172ff50bb9c2602d60c6ef53777c7e) contains the four-page note dated 30 December 2026, the Lean sources and the [nine-theorem replay record](https://github.com/zmddyg/sparse-determinants/blob/397cdf63c1172ff50bb9c2602d60c6ef53777c7e/checks/replay.json). The formal proof compares derivatives on a finite interval and uses weaker intermediate loss terms, as detailed in the [proof guide](REVIEW.md). The rest of the longer fractional-covers manuscript is outside the scope of this repository.

Generative AI produced the mathematical development, exposition and verification code. Independent human review of the mathematics, correspondence of the formal statements, prior work and authorship is pending. The hosting account is not an authorship statement. This work has not been submitted for publication.
