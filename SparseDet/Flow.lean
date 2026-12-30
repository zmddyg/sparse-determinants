module

public import SparseDet.Loss
public import SparseDet.Pointwise

@[expose] public section

/-! Restrict the energy to pairs of columns of degree exactly `r`. -/

namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

theorem flowAt_nonneg (hb : Binary C) (hr : 3 ≤ r) (j : Fin n) : 0 ≤ flowAt C r j := by
  unfold flowAt
  refine Finset.sum_nonneg fun l _ => ?_
  split
  · exact mul_nonneg (gram_nonneg hb hr j l) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact le_rfl

private lemma common_shift_bound (hr : 3 ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x y : ℝ) :
    (x - y)^2 / (r^2)^2 ≤ (x / shift (r-1) t (r*r) - y / shift (r-1) t (r*r))^2 := by
  have hgap : 0 ≤ r*r - (r-1) := by nlinarith [sq_nonneg (r-1)]
  have hp : 0 < shift (r-1) t (r*r) := by
    unfold shift
    exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ht.1 hgap)
  have hle : shift (r-1) t (r*r) ≤ r^2 := by
    unfold shift
    linarith only [mul_le_mul_of_nonneg_right ht.2 hgap]
  rw [← sub_div, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hp 2) (pow_le_pow_left₀ hp.le hle 2)

/-- The regular pairs have the same shift, and the remaining terms are nonnegative. -/
theorem flow_energy (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    flow C r / (r^2)^2 ≤ energy (gram C r) (fun j => r * col C j) (r-1) t := by
  -- Nonsingularity is used in the spectral comparison, but is unnecessary for this step.
  have _ := hn
  unfold flow flowAt energy
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · simp only [h.1, h.2]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (gram_nonneg hb hr j l)
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => common_shift_bound hr ht _ _
  · rw [zero_div]
    exact mul_nonneg (gram_nonneg hb hr j l) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end SparseDet
