module

public import SparseDet.Definitions

@[expose] public section

/-! An integer clears a real matrix if every scaled entry is an integer. -/

noncomputable section
namespace SparseDet

def Clears {n : ℕ} (A : Mat n) (d : ℕ) : Prop :=
  ∀ i j, ∃ z : ℤ, (d:ℝ) * A i j = (z:ℝ)

def IsLeastDen {n : ℕ} (A : Mat n) (d : ℕ) : Prop :=
  0 < d ∧ Clears A d ∧ ∀ e : ℕ, 0 < e → Clears A e → d ≤ e

end SparseDet
