module

public import SparseDet.Loss

@[expose] public section

/-! Count columns outside plane blocks using the Gram mass of bad columns. -/

open Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

/-- A row shared with a good column contributes exactly one to the Gram entry. -/
private theorem touch_one_le_gram (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    {j k : Fin n} (hj : Good C r j) (ht : Touch C j k) : 1 ≤ gram C r k j := by
  obtain ⟨i, hij, hik⟩ := ht
  have hr' : 0 < r := by linarith
  rw [gram_apply]
  calc
    (1 : ℝ) = C i k * (r / row C i) * C i j := by
      rw [hj.2.1 i hij, hij, hik, div_self hr'.ne', mul_one, mul_one]
    _ ≤ _ := single_le_sum (fun l _ => mul_nonneg (mul_nonneg (hb.entry_nonneg l k)
      (div_nonneg hr'.le (row_pos hb hn l).le)) (hb.entry_nonneg l j)) (mem_univ i)

/-- Charge each exceptional column to a bad neighbor, its own degree, or its flow. -/
private theorem outside_indicator_le (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (hf : ∀ j, 0 ≤ flowAt C r j)
    (hl : ∀ j, Good C r j → (∀ k, Touch C j k → Good C r k) →
      OnPlane C r j ∨ 1 ≤ flowAt C r j) (j : Fin n) :
    (if ¬ OnPlane C r j then (1 : ℝ) else 0) ≤
      (∑ k, if Good C r k then (0 : ℝ) else gram C r k j) +
      (if Good C r j then (0 : ℝ) else col C j) + flowAt C r j := by
  have hg (k : Fin n) : 0 ≤ if Good C r k then (0 : ℝ) else gram C r k j := by
    split
    · exact le_rfl
    · exact gram_nonneg hb hr k j
  have hs := sum_nonneg (s := univ) (fun k _ => hg k)
  by_cases hp : OnPlane C r j
  · rw [ite_eq_right (not_not.mpr hp)]
    refine add_nonneg (add_nonneg hs ?_) (hf j)
    split
    · exact le_rfl
    · exact (col_pos hb hn j).le
  rw [ite_eq_left hp]
  by_cases hj : Good C r j
  · rw [ite_eq_left hj, add_zero]
    by_cases hall : ∀ k, Touch C j k → Good C r k
    · exact le_add_of_nonneg_of_le hs ((hl j hj hall).resolve_left hp)
    obtain ⟨k, hk⟩ := not_forall.mp hall
    obtain ⟨ht, hbad⟩ := not_imp.mp hk
    have hle := single_le_sum (fun l _ => hg l) (mem_univ k)
    rw [ite_eq_right hbad] at hle
    exact ((touch_one_le_gram hb hn hr hj ht).trans hle).trans
      (le_add_of_nonneg_right (hf j))
  · rw [ite_eq_right hj]
    exact (le_add_of_nonneg_of_le hs (col_one_le hb hn j)).trans (le_add_of_nonneg_right (hf j))

/-- Each bad column contributes its degree and a total Gram mass of `r` times that degree. -/
theorem outside_le (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (hf : ∀ j, 0 ≤ flowAt C r j)
    (hl : ∀ j, Good C r j → (∀ k, Touch C j k → Good C r k) →
      OnPlane C r j ∨ 1 ≤ flowAt C r j) :
    (outside C r : ℝ) ≤ (r+1) * (∑ j, if Good C r j then (0 : ℝ) else col C j) + flow C r := by
  have hs : (∑ j, ∑ k, if Good C r k then (0 : ℝ) else gram C r k j) =
      r * (∑ k, if Good C r k then (0 : ℝ) else col C k) := by
    rw [sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : Good C r k <;> simp [hk, gram_rowsum hb hn]
  calc
    (outside C r : ℝ) = ∑ j, if ¬ OnPlane C r j then (1 : ℝ) else 0 := by
      rw [← sum_filter, outside]
      simp
    _ ≤ ∑ j, ((∑ k, if Good C r k then (0 : ℝ) else gram C r k j) +
        (if Good C r j then (0 : ℝ) else col C j) + flowAt C r j) :=
      sum_le_sum fun j _ => outside_indicator_le hb hn hr hf hl j
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, hs, add_mul, one_mul, flow]

end SparseDet
