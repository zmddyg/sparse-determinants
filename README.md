# Sparse binary determinants under a total budget of ones

Private working copy. Authorship and release are pending review. This repository has not been submitted for publication.

[Read the four-page manuscript](paper/sparse-determinants.pdf) or [inspect its self-contained TeX source](paper/sparse-determinants.tex). It is an extract of a larger manuscript on fractional covers. Credit to earlier work, especially Tripodo's integer-density theorem, appears with the argument.

## Formalization in progress

The target is a Lean 4 proof for all real densities at least three, with no regularity condition on the individual rows or columns. The files in this initial commit contain definitions and auxiliary lemmas only. The full theorem is not certified by this revision.

The Lean project pins Mathlib and its toolchain. To build the checked files, run

```sh
lake exe cache get
lake build
```

The separate command `python -B checks/sparse_probe.py` verifies twelve finite instances by rational arithmetic and rigorously bounded logarithm series. It is a cross-check and plays no role as a proof of a universal claim.

Generative AI was used for the mathematical development, exposition and verification code. Human verification of the research claims and priority is pending. The account that hosts this repository is not an authorship statement.
