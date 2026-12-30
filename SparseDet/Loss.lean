module

public import SparseDet.Gram
public import SparseDet.RowBound
public import SparseDet.Supporting

@[expose] public section

/-! Loss terms and the incidence formulation of isolated projective plane components. -/

noncomputable section
open Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ}

def rowErr (C : Mat n) (r : ℝ) : ℝ :=
  ∑ i, (row C i / r - 1)^2 / (row C i / r)
def colErr (C : Mat n) (r : ℝ) : ℝ :=
  ∑ j, (col C j - r)^2 / (1 + lam r * (col C j-r)/r)
def repErr (C : Mat n) (r : ℝ) : ℝ :=
  ∑ j, f (r-1) (r * col C j) * E C r j
def flowAt (C : Mat n) (r : ℝ) (j : Fin n) : ℝ :=
  ∑ l, if col C j = r ∧ col C l = r then
         gram C r j l * ∑ k, (centered (gram C r) (r-1) k j -
                                centered (gram C r) (r-1) k l)^2
       else 0
def flow (C : Mat n) (r : ℝ) : ℝ := ∑ j, flowAt C r j
def loss (C : Mat n) (r : ℝ) : ℝ :=
  rowSlack r * rowErr C r + coeff r * omegaC r * colErr C r + repErr C r +
    flow C r / (6 * (r - 1) * (r^2)^2)

def Touch (C : Mat n) (j k : Fin n) : Prop := ∃ i, C i j = 1 ∧ C i k = 1
def Good (C : Mat n) (r : ℝ) (j : Fin n) : Prop :=
  col C j = r ∧ (∀ i, C i j = 1 → row C i = r) ∧
  ∀ k, j ≠ k → ∀ i l, C i j = 1 → C i k = 1 → C l j = 1 → C l k = 1 → i = l
def Closed (C : Mat n) (j : Fin n) : Finset (Fin n) :=
  univ.filter (Touch C j)

/-- A component of the incidence graph written in terms of its columns.
    Each incident row has exactly r ones, all inside the block. -/
def PlaneBlock (C : Mat n) (r : ℝ) (S : Finset (Fin n)) : Prop :=
  (S.card : ℝ) = V r ∧
  (∀ j ∈ S, Good C r j) ∧
  (∀ j ∈ S, ∀ k, Touch C j k ↔ k ∈ S)
def OnPlane (C : Mat n) (r : ℝ) (j : Fin n) : Prop :=
  ∃ S : Finset (Fin n), j ∈ S ∧ PlaneBlock C r S
def outside (C : Mat n) (r : ℝ) : ℕ := (univ.filter fun j => ¬ OnPlane C r j).card

end SparseDet
