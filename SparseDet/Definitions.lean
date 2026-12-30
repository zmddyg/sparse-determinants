module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Scalar quantities and matrices used in the sparse determinant bound. -/

noncomputable section
open Real Matrix
namespace SparseDet

def V (r : ℝ) : ℝ := r ^ 2 - (r - 1)
def ell (r : ℝ) : ℝ := (log (r - 1) + log (r ^ 2 / (r - 1)) / V r) / 2
def remLog (a z : ℝ) : ℝ := (z - a) / a - log (z / a)
def f (a z : ℝ) : ℝ := remLog a z / (z - a) ^ 2
def coeff (r : ℝ) : ℝ := f (r - 1) (r ^ 2)
def lam (r : ℝ) : ℝ := (2 * r ^ 2 * coeff r - 1 / (r - 1)) / (V r * coeff r)
def slope (r : ℝ) : ℝ := 1 / r - 1 / (2 * (r-1)) + (r - 1/2) * coeff r
def Q (r m b : ℝ) : ℝ := m ^ 2 - r*m + (r-1)^2 + b
def omegaC (r : ℝ) : ℝ := lam r * (lam r * (V r / r^2 - 1/4) - 1/r)
def rowSlack (r : ℝ) : ℝ := 3 / (2 * (r+2)) - (3*r-2) / (6 * (r-1)^2)

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def Binary (C : Mat n) : Prop := ∀ i j, C i j = 0 ∨ C i j = 1
def row (C : Mat n) (i : Fin n) : ℝ := ∑ j, C i j
def col (C : Mat n) (j : Fin n) : ℝ := ∑ i, C i j
def weight (C : Mat n) : ℝ := ∑ i, row C i
def gram (C : Mat n) (r : ℝ) : Mat n :=
  Cᵀ * Matrix.diagonal (fun i => r / row C i) * C
def U (C : Mat n) (r : ℝ) (j : Fin n) : ℝ :=
  ∑ i, C i j * (r / row C i - 1)^2
def sq (M : Mat n) (a : ℝ) (j : Fin n) : ℝ :=
  ∑ i, (M i j - if i = j then a else 0)^2
def shift (a t z : ℝ) : ℝ := a + t * (z - a)
def centered (M : Mat n) (a : ℝ) (i j : Fin n) : ℝ :=
  M i j - if i = j then a else 0

def energy (M : Mat n) (b : Fin n → ℝ) (a t : ℝ) : ℝ :=
  ∑ j, ∑ l, M j l * ∑ k,
    (centered M a k j / shift a t (b j) - centered M a k l / shift a t (b l))^2

end SparseDet
