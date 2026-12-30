module

public import SparseDet.Loss

@[expose] public section

/-! Centered Gram columns and the local criterion for a plane block. -/

noncomputable section
open Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

theorem touch_self (hb : Binary C) (hn : C.det ≠ 0) (j : Fin n) : Touch C j j := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt (Matrix.det_eq_zero_of_column_eq_zero (A := C) j) hn)
  exact ⟨i, (hb i j).resolve_left hi, (hb i j).resolve_left hi⟩

theorem good_touch_self (hb : Binary C) (hr : 3 ≤ r) {j : Fin n} (hg : Good C r j) :
    Touch C j j := by
  by_contra h
  have hz : col C j = 0 := by
    refine sum_eq_zero fun i _ => ?_
    exact (hb i j).resolve_right (fun hi => h ⟨i, hi, hi⟩)
  linarith [hg.1]

theorem mem_closed_iff (C : Mat n) (j k : Fin n) : k ∈ Closed C j ↔ Touch C j k := by
  simp [Closed]

/-- The row normalization cancels on all rows incident with a good column. -/
theorem good_gram_eq (hb : Binary C) (hr : 3 ≤ r) {j : Fin n} (hg : Good C r j)
    (k : Fin n) : gram C r j k = ∑ i, C i j * C i k := by
  have hr' : r ≠ 0 := by linarith
  rw [gram_apply]
  refine sum_congr rfl fun i _ => ?_
  rcases hb i j with h | h
  · simp [h]
  · rw [hg.2.1 i h, div_self hr', mul_one]

theorem good_gram_diag (hb : Binary C) (hr : 3 ≤ r) {j : Fin n} (hg : Good C r j) :
    gram C r j j = r := by
  calc
    _ = col C j := by
      rw [good_gram_eq hb hr hg, col]
      refine sum_congr rfl fun i _ => ?_
      rcases hb i j with h | h <;> simp [h]
    _ = _ := hg.1

theorem good_gram_offdiag (hb : Binary C) (hr : 3 ≤ r) {j k : Fin n}
    (hg : Good C r j) (hjk : j ≠ k) :
    gram C r j k = if Touch C j k then 1 else 0 := by
  have hz (i : Fin n) (h : ¬ (C i j = 1 ∧ C i k = 1)) : C i j * C i k = 0 := by
    rcases hb i j with h₁ | h₁
    · rw [h₁, zero_mul]
    · rw [(hb i k).resolve_right (fun h₂ => h ⟨h₁, h₂⟩), mul_zero]
  rw [good_gram_eq hb hr hg]
  split
  · next h =>
      obtain ⟨i, hij, hik⟩ := h
      rw [sum_eq_single i]
      · rw [hij, hik, one_mul]
      · intro l _ hli
        exact hz l (fun hl => hli (hg.2.2 k hjk l i hl.1 hl.2 hij hik))
      · simp
  · next h =>
      exact sum_eq_zero (fun i _ => hz i (fun hi => h ⟨i, hi⟩))

private theorem centered_of_self (hb : Binary C) (hr : 3 ≤ r)
    {j : Fin n} (hg : Good C r j) (hj : Touch C j j) (k : Fin n) :
    centered (gram C r) (r-1) k j = if Touch C j k then 1 else 0 := by
  by_cases hjk : j = k
  · subst k
    rw [centered, good_gram_diag hb hr hg, ite_eq_left rfl, ite_eq_left hj]
    ring
  · rw [centered, ite_eq_right (Ne.symm hjk), sub_zero, gram_symm, good_gram_offdiag hb hr hg hjk]

/-- This version also applies before nonsingularity has been established. -/
theorem good_centered_of_good (hb : Binary C) (hr : 3 ≤ r)
    {j : Fin n} (hg : Good C r j) (k : Fin n) :
    centered (gram C r) (r-1) k j = if Touch C j k then 1 else 0 :=
  centered_of_self hb hr hg (good_touch_self hb hr hg) k

/-- For a good column the centered vector is the indicator of its closed neighborhood. -/
theorem good_centered (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    {j : Fin n} (hg : Good C r j) (k : Fin n) :
    centered (gram C r) (r-1) k j = if Touch C j k then 1 else 0 :=
  centered_of_self hb hr hg (touch_self hb hn j) k

theorem good_closed_card (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    {j : Fin n} (hg : Good C r j) : ((Closed C j).card : ℝ) = V r := by
  have hsum : ∑ k, gram C r k j = r * col C j := by
    simp_rw [fun k => gram_symm C r k j]
    exact gram_rowsum hb hn r j
  calc
    _ = ∑ k, if Touch C j k then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [Closed]
    _ = ∑ k, centered (gram C r) (r-1) k j := by
      simp only [good_centered hb hn hr hg]
    _ = _ := by
      unfold centered
      rw [sum_sub_distrib, hsum, hg.1, V]
      simp [pow_two]

/-- One discrepancy of the two indicator columns gives at least one unit of flow. -/
private theorem flowAt_ge_of_discrepancy (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    {j k l : Fin n} (hg : Good C r j) (hkg : Good C r k) (hjk : Touch C j k)
    (hd : ¬ (Touch C k l ↔ Touch C j l)) : 1 ≤ flowAt C r j := by
  have hne : j ≠ k := by
    rintro rfl
    exact hd Iff.rfl
  unfold flowAt
  refine le_trans ?_ (single_le_sum ?_ (mem_univ k))
  · rw [ite_eq_left ⟨hg.1, hkg.1⟩, good_gram_offdiag hb hr hg hne, ite_eq_left hjk, one_mul]
    refine le_trans ?_ (single_le_sum (fun x _ => sq_nonneg _) (mem_univ l))
    rw [good_centered hb hn hr hg, good_centered hb hn hr hkg]
    by_cases hjl : Touch C j l
    · have hkl : ¬ Touch C k l := fun h => hd ⟨fun _ => hjl, fun _ => h⟩
      simp [hjl, hkl]
    · have hkl : Touch C k l := by
        by_contra hk
        exact hd ⟨fun h => (hk h).elim, fun h => (hjl h).elim⟩
      norm_num [hjl, hkl]
  · intro x _
    split
    · exact mul_nonneg (gram_nonneg hb hr j x) (sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_rfl

/-- If all neighbors are good, either they form one isolated plane block or some
    neighbor has a different centered column and contributes positive flow. -/
theorem good_flow_or_plane (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (j : Fin n) (hg : Good C r j) (hall : ∀ k, Touch C j k → Good C r k) :
    OnPlane C r j ∨ 1 ≤ flowAt C r j := by
  by_cases h : ∀ k, Touch C j k → ∀ l, Touch C k l ↔ Touch C j l
  · left
    refine ⟨Closed C j, (mem_closed_iff C j j).mpr (touch_self hb hn j),
      good_closed_card hb hn hr hg, ?_, ?_⟩
    · exact fun k hk => hall k ((mem_closed_iff C j k).mp hk)
    · intro k hk l
      exact (h k ((mem_closed_iff C j k).mp hk) l).trans (mem_closed_iff C j l).symm
  · right
    obtain ⟨k, hk⟩ := not_forall.mp h
    obtain ⟨hjk, hne⟩ := not_imp.mp hk
    obtain ⟨l, hl⟩ := not_forall.mp hne
    exact flowAt_ge_of_discrepancy hb hn hr hg (hall k hjk) hjk hl

end SparseDet
