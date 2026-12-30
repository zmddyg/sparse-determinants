module

public import SparseDet.Comparison
public import SparseDet.TotalCost
public import SparseDet.BadMass
public import SparseDet.Counting
public import SparseDet.LocalPlane

@[expose] public section

/-!
# Total-budget bound and linear stability

The constants in this file depend only on the real parameter r. Integrality
is used for stability, not for the tangent bound or for the budget estimate.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

theorem loss_bound (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    2 * Real.log |C.det| ≤
      2 * ((n:ℝ) * ell r + slope r * (weight C - r * ↑n)) - loss C r :=
  (log_spectral_bound hb hn hr).trans (total_cost hb hn hr)

theorem loss_nonneg (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) : 0 ≤ loss C r := by
  have h₁ := mul_nonneg (rowSlack_pos hr).le (rowErr_nonneg hb hn hr)
  have h₂ := mul_nonneg (mul_pos (coeff_pos hr) (omegaC_pos hr)).le (colErr_nonneg hb hn hr)
  have h₃ := repErr_nonneg hb hn hr
  have hf : 0 ≤ flow C r := sum_nonneg (fun j _ => flowAt_nonneg hb hr j)
  have ha : 0 < r-1 := by linarith
  exact add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃)
    (div_nonneg hf (by positivity))

private lemma exp_bound {x : ℝ} (h : C.det ≠ 0 → log |C.det| ≤ x) :
    |C.det| ≤ exp x := by
  by_cases hn : C.det = 0
  · simpa [hn] using (Real.exp_pos x).le
  exact (Real.log_le_iff_le_exp (abs_pos.mpr hn)).mp (h hn)

/-- Affine bound with the *actual total* number of ones. -/
theorem tangent_bound (hb : Binary C) (hr : 3 ≤ r) :
    |C.det| ≤ Real.exp ((n:ℝ)*ell r + slope r * (weight C - r*↑n)) := by
  apply exp_bound
  intro hn
  linarith only [loss_bound hb hn hr, loss_nonneg hb hn hr]

/-- The number of ones is the only sparsity constraint. -/
theorem budget_bound (hb : Binary C) (hr : 3 ≤ r) (hw : weight C ≤ r * ↑n) :
    |C.det| ≤ Real.exp ((n:ℝ) * ell r) := by
  refine (tangent_bound hb hr).trans (Real.exp_le_exp.mpr ?_)
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (slope_pos hr).le (sub_nonpos.mpr hw))

private lemma mass_to_loss {P F A B K D : ℝ} (hP : 0 ≤ P) (hF : 0 ≤ F)
    (hD : 0 < D) (hK : 0 < K) (hA : 0 ≤ A)
    (hB : B ≤ K * P) :
    A * B + F ≤ (A * K + D) * (P + F / D) := by
  calc
    _ ≤ A * (K * P) + F := by gcongr
    _ = A * K * P + D * (F / D) := by rw [mul_div_cancel₀ _ hD.ne', mul_assoc A K]
    _ ≤ _ := by
      rw [mul_add (A*K + D)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hP)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hA hK.le))
          (div_nonneg hF hD.le))

/-- Every column outside a plane component incurs a positive uniform charge.
The quantified constant precedes the order and the matrix. -/
theorem outside_loss (r : ℝ) (hr : 3 ≤ r) (hint : ∃ q : ℕ, r = q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (C : Mat n), Binary C → C.det ≠ 0 →
      (outside C r : ℝ) ≤ K * loss C r := by
  obtain ⟨K,hK,hm⟩ := bad_mass_bound r hr hint
  have ha : 0 < r-1 := by linarith
  have hA : 0 < r+1 := by linarith
  have hr0 : 0 < r := by linarith
  let D := 6 * (r-1) * (r^2)^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(r+1)*K+D, by positivity, ?_⟩
  intro n C hb hn
  have hp := add_nonneg (add_nonneg
    (mul_nonneg (rowSlack_pos hr).le (rowErr_nonneg hb hn hr))
    (mul_nonneg (mul_pos (coeff_pos hr) (omegaC_pos hr)).le (colErr_nonneg hb hn hr)))
    (repErr_nonneg hb hn hr)
  have hf : 0 ≤ flow C r := sum_nonneg (fun j _ => flowAt_nonneg hb hr j)
  exact (outside_le hb hn hr (flowAt_nonneg hb hr) (good_flow_or_plane hb hn hr)).trans
    (mass_to_loss hp hf hD hK hA.le (hm C hb hn))

theorem stable_tangent (r : ℝ) (hr : 3 ≤ r) (hint : ∃ q : ℕ, r = q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} (C : Mat n), Binary C →
      |C.det| ≤ exp ((n:ℝ) * ell r + slope r * (weight C - r * ↑n) -
        ε * (outside C r : ℝ)) := by
  obtain ⟨K,hK,hout⟩ := outside_loss r hr hint
  refine ⟨1/(2*K), by positivity, ?_⟩
  intro n C hb
  apply exp_bound
  intro hn
  have hl : (1/(2*K)) * (outside C r : ℝ) ≤ loss C r / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 2*K)]
    linarith only [hout C hb hn]
  linarith only [hl, loss_bound hb hn hr]

end SparseDet
