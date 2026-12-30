module

public import SparseDet.Parameters

@[expose] public section

/-! The rate of the common denominator contributed by the plane components. -/

namespace SparseDet

/-- The gap per column is `(V r - 3) * log (r - 1) / (2 * V r)`.
With this choice the exponential bound is attained by the factor `q * (q - 1)`. -/
theorem plane_rate {q : ℕ} (hq : 3 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ((q * (q-1) : ℕ) : ℝ) ≤ Real.exp ((ell (q:ℝ) - ε) * V (q:ℝ)) := by
  have hr : (3:ℝ) ≤ q := by exact_mod_cast hq
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
  generalize (q:ℝ) = r at hr ⊢
  have hr' : 0 < r := by linarith
  have ha : 1 < r - 1 := by linarith
  have ha' := zero_lt_one.trans ha
  have hv : 3 < V r := by unfold V; nlinarith [sq_nonneg (r-3)]
  have hv' : 0 < V r := by linarith
  let ε := (V r - 3) * Real.log (r-1) / (2 * V r)
  have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hv) (Real.log_pos ha)) (by positivity)
  have hexact : (ell r - ε) * V r = Real.log (r * (r-1)) := by
    rw [ell, Real.log_mul hr'.ne' ha'.ne', Real.log_div (pow_ne_zero 2 hr'.ne') ha'.ne',
      Real.log_pow]
    unfold ε
    norm_num
    field_simp
    ring
  refine ⟨ε, hε, ?_⟩
  rw [hexact, Real.exp_log (mul_pos hr' ha')]

end SparseDet
