module

public import SparseDet.Loss

@[expose] public section

/-!
# Summing the costs

The linear terms in the diagonal of the Gram matrix sum to zero. The terms
in the column degrees and in the row logarithms combine to give the slope.
The bound retains all four nonnegative contributions to the loss.
-/

noncomputable section
open Finset
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

theorem slope_pos (hr : 3 ≤ r) : 0 < slope r := by
  have hr' : 0 < r := by linarith
  unfold slope
  exact add_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hr' (by linarith)))
    (mul_pos (by linarith) (coeff_pos hr))

theorem twice_ell (hr : 3 ≤ r) :
    2 * ell r = Real.log (r-1) + 1/(r-1) - coeff r * V r := by
  have ha : 0 < r - 1 := by linarith
  have hv : 0 < V r := by unfold V; nlinarith [sq_nonneg (r-1)]
  have hc : coeff r = (V r / (r-1) - Real.log (r^2 / (r-1))) / V r ^ 2 := rfl
  rw [ell, hc]
  field_simp
  ring

theorem twice_slope (hr : 3 ≤ r) :
    2 * slope r = 1/r - coeff r * (1 - V r * lam r / r) := by
  have hr' : 0 < r := by linarith
  have ha : 0 < r - 1 := by linarith
  have hv : 0 < V r := by unfold V; nlinarith [sq_nonneg (r-1)]
  have hc := coeff_pos hr
  unfold slope lam
  field_simp
  ring

private theorem row_cost (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    (∑ i, Real.log (row C i / r)) + (r * f (r-1) r + rowSlack r) * rowErr C r ≤
      1/r * (weight C - r * ↑n) := by
  have hr' : 0 < r := by linarith
  rw [rowErr, Finset.mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ i, (row C i / r - 1) := sum_le_sum fun i _ =>
      row_log hr (div_le_div_of_nonneg_right (row_one_le hb hn i) hr'.le)
    _ = _ := by
      rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, weight]
      field_simp

/- Charge the negative contribution of U at the largest possible value of f. -/
private theorem column_cost (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) (j : Fin n) :
    coeff r * V r + coeff r * r * (gram C r j j - r) +
      coeff r * (1 - V r * lam r / r) * (col C j - r) +
      coeff r * omegaC r * ((col C j-r)^2 / (1 + lam r * (col C j-r)/r)) +
      f (r-1) (r * col C j) * E C r j ≤
      f (r-1) (r * col C j) * sq (gram C r) (r-1) j + f (r-1) r * U C r j := by
  have hr' : 0 < r := by linarith
  have hc := col_one_le hb hn j
  have hs := supporting (m := gram C r j j) hr hc
  rw [mul_div_assoc (omegaC r)] at hs
  have hf := f_anti (by linarith : 0 < r-1) (by linarith : r-1 < r)
    (le_mul_of_one_le_right hr'.le hc)
  rw [sq_eq hb hn]
  linarith only [hs, mul_le_mul_of_nonneg_right hf (U_nonneg C hb r j)]

private theorem column_cost_sum (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    (↑n : ℝ) * (coeff r * V r) + coeff r * (1 - V r * lam r / r) * (weight C - r * ↑n) +
      coeff r * omegaC r * colErr C r + repErr C r ≤
      (∑ j, f (r-1) (r * col C j) * sq (gram C r) (r-1) j) + r * f (r-1) r * rowErr C r := by
  have h := sum_le_sum (s := univ) fun j _ => column_cost hb hn hr j
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, gram_trace hb hn, sum_col, sum_U hb hn hr] at h
  unfold colErr rowErr repErr
  linarith only [h]

theorem total_cost (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    (↑n : ℝ) * (Real.log (r-1) + 1/(r-1)) + (∑ i, Real.log (row C i / r)) -
      (∑ j, f (r-1) (r * col C j) * sq (gram C r) (r-1) j) -
      flow C r / (6 * (r-1) * (r^2)^2) ≤
      2 * ((↑n : ℝ) * ell r + slope r * (weight C - r * ↑n)) - loss C r := by
  rw [loss, mul_add 2 ((n : ℝ) * ell r), mul_left_comm 2 (n : ℝ), ← mul_assoc 2 (slope r),
    twice_ell hr, twice_slope hr]
  linarith only [row_cost hb hn hr, column_cost_sum hb hn hr]

end SparseDet
