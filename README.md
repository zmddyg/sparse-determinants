# Sparse binary determinants under a total budget of ones

Private working copy. Authorship and release are pending review. This repository has not been submitted for publication.

[Read the four-page manuscript](paper/sparse-determinants.pdf) or [inspect its self-contained TeX source](paper/sparse-determinants.tex). It is an extract of a larger manuscript on fractional covers. Credit to earlier work, especially Tripodo's integer-density theorem, appears with the argument.

## Formalization

[The main statements](SparseDet/Paper.lean) are proved for all real densities at least three with no regularity condition on individual row or column sums. The stronger stability bound has an integer density and a constant independent of the matrix order. [The corollary](SparseDet/Denominator.lean) controls the least common denominator of the inverse. These statements concern the four-page determinant extract only.

The proof uses derivatives on a compact interval in place of improper matrix integration. It retains only the energy of pairs of columns of the given degree. This yields sufficient slack for stability without a claim that every intermediate constant is identical to the one in the manuscript.

The Lean project pins Mathlib and its toolchain. To build the checked files, run

```sh
lake exe cache get Mathlib.Analysis.Matrix.Spectrum Mathlib.Analysis.Matrix.PosDef Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Tactic
lake build SparseDet
lake env lean Audit.lean
```

The separate command `python -B checks/sparse_probe.py` verifies twelve finite instances by rational arithmetic and rigorously bounded logarithm series. It is a cross-check and plays no role as a proof of a universal claim.

Generative AI was used for the mathematical development, exposition and verification code. Human verification of the research claims and priority is pending. The account that hosts this repository is not an authorship statement.
