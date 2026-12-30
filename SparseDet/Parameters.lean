module

public import SparseDet.TotalCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The derivative of the plane constant and its real-power formulation. -/

noncomputable section
namespace SparseDet

theorem ell_hasDeriv {r : ℝ} (hr : 3 ≤ r) : HasDerivAt ell (slope r) r := by
  have hr' : 0 < r := by linarith
  have ha : 0 < r - 1 := by linarith
  have hv : 0 < r^2 - (r-1) := by nlinarith [sq_nonneg (r-1)]
  have h₁ := (hasDerivAt_id' r).sub_const 1
  have h₂ := (hasDerivAt_id' r).fun_pow 2
  have hlog := (h₂.fun_div h₁ ha.ne').log (div_pos (pow_pos hr' 2) ha).ne'
  have h := (h₁.log ha.ne').fun_add (hlog.fun_div (h₂.fun_sub h₁) hv.ne')
  refine (h.div_const 2).congr_deriv ?_
  norm_num [slope, coeff, f, remLog]
  field_simp
  ring

theorem ell_deriv {r : ℝ} (hr : 3 ≤ r) : deriv ell r = slope r :=
  (ell_hasDeriv hr).deriv

theorem budget_rpow (n : ℕ) {r : ℝ} (hr : 3 ≤ r) :
    Real.exp ((n:ℝ) * ell r) = (r * (r-1) ^ ((V r - 1) / 2)) ^ ((n:ℝ) / V r) := by
  have hr' : 0 < r := by linarith
  have ha : 0 < r - 1 := by linarith
  have hv : 0 < V r := by unfold V; nlinarith [sq_nonneg (r-1)]
  have hp := Real.rpow_pos_of_pos ha ((V r - 1) / 2)
  rw [Real.rpow_def_of_pos (mul_pos hr' hp), Real.log_mul hr'.ne' hp.ne', Real.log_rpow ha,
    ell, Real.log_div (pow_ne_zero 2 hr'.ne') ha.ne', Real.log_pow]
  congr 1
  norm_num
  field_simp
  ring

end SparseDet
