module

public import SparseDet.Definitions

@[expose] public section

/-! Degree counts, row sums and the column cost for the one-sided Gram matrix. -/

noncomputable section
open Matrix Finset
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

theorem Binary.entry_nonneg (hb : Binary C) (i j : Fin n) : 0 ≤ C i j := by
  rcases hb i j with h | h <;> simp [h]

private theorem sum_binary_eq_card (a : Fin n → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    ∑ i, a i = ((univ.filter fun i => a i = 1).card : ℝ) := by
  calc
    _ = ∑ i, if a i = 1 then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rcases ha i with h | h <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp

theorem row_eq_card (hb : Binary C) (i : Fin n) :
    row C i = ((univ.filter fun j => C i j = 1).card : ℝ) :=
  sum_binary_eq_card (C i) (hb i)

theorem col_eq_card (hb : Binary C) (j : Fin n) :
    col C j = ((univ.filter fun i => C i j = 1).card : ℝ) :=
  sum_binary_eq_card (fun i => C i j) (fun i => hb i j)

theorem row_nat (hb : Binary C) (i : Fin n) : ∃ k : ℕ, row C i = k :=
  ⟨_, row_eq_card hb i⟩

theorem col_nat (hb : Binary C) (j : Fin n) : ∃ k : ℕ, col C j = k :=
  ⟨_, col_eq_card hb j⟩

theorem row_one_le (hb : Binary C) (hn : C.det ≠ 0) (i : Fin n) : 1 ≤ row C i := by
  obtain ⟨j, hj⟩ := not_forall.mp (mt (det_eq_zero_of_row_eq_zero (A := C) i) hn)
  rw [← (hb i j).resolve_left hj, row]
  exact single_le_sum (fun k _ => hb.entry_nonneg i k) (mem_univ j)

theorem col_one_le (hb : Binary C) (hn : C.det ≠ 0) (j : Fin n) : 1 ≤ col C j := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt (det_eq_zero_of_column_eq_zero (A := C) j) hn)
  rw [← (hb i j).resolve_left hi, col]
  exact single_le_sum (fun k _ => hb.entry_nonneg k j) (mem_univ i)

theorem row_pos (hb : Binary C) (hn : C.det ≠ 0) (i : Fin n) : 0 < row C i :=
  zero_lt_one.trans_le (row_one_le hb hn i)

theorem col_pos (hb : Binary C) (hn : C.det ≠ 0) (j : Fin n) : 0 < col C j :=
  zero_lt_one.trans_le (col_one_le hb hn j)

theorem sum_col (C : Mat n) : ∑ j, col C j = weight C := by
  unfold col weight row
  exact sum_comm

theorem gram_apply (C : Mat n) (r : ℝ) (j k : Fin n) :
    gram C r j k = ∑ i, C i j * (r / row C i) * C i k := by
  rw [gram, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

theorem gram_symm (C : Mat n) (r : ℝ) (j k : Fin n) :
    gram C r j k = gram C r k j := by
  rw [gram_apply, gram_apply]
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem gram_term_nonneg (hb : Binary C) (hr : 3 ≤ r) (i j k : Fin n) :
    0 ≤ C i j * (r / row C i) * C i k := by
  have hd : 0 ≤ row C i := sum_nonneg (fun l _ => hb.entry_nonneg i l)
  have ht : 0 ≤ r / row C i := div_nonneg (by linarith) hd
  exact mul_nonneg (mul_nonneg (hb.entry_nonneg i j) ht) (hb.entry_nonneg i k)

theorem gram_nonneg (hb : Binary C) (hr : 3 ≤ r) (j k : Fin n) :
    0 ≤ gram C r j k := by
  rw [gram_apply]
  exact sum_nonneg fun i _ => gram_term_nonneg hb hr i j k

theorem gram_rowsum (hb : Binary C) (hn : C.det ≠ 0) (r : ℝ) (j : Fin n) :
    ∑ k, gram C r j k = r * col C j := by
  simp only [gram_apply]
  rw [sum_comm, col, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  change C i j * (r / row C i) * row C i = r * C i j
  rw [mul_assoc, div_mul_cancel₀ _ (row_pos hb hn i).ne', mul_comm]

theorem gram_diag (hb : Binary C) (r : ℝ) (j : Fin n) :
    gram C r j j = ∑ i, C i j * (r / row C i) := by
  rw [gram_apply]
  refine sum_congr rfl fun i _ => ?_
  rcases hb i j with h | h <;> simp [h]

theorem gram_trace (hb : Binary C) (hn : C.det ≠ 0) (r : ℝ) :
    ∑ j, gram C r j j = ↑n * r := by
  simp only [gram_diag hb]
  rw [sum_comm]
  calc
    _ = ∑ _ : Fin n, r := by
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      change row C i * (r / row C i) = r
      rw [mul_comm, div_mul_cancel₀ _ (row_pos hb hn i).ne']
    _ = _ := by simp

theorem U_nonneg (C : Mat n) (hb : Binary C) (r : ℝ) (j : Fin n) : 0 ≤ U C r j :=
  sum_nonneg fun i _ => mul_nonneg (hb.entry_nonneg i j) (sq_nonneg _)

theorem sum_U (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    ∑ j, U C r j = r * ∑ i, (row C i / r - 1)^2 / (row C i / r) := by
  unfold U
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  change row C i * (r / row C i - 1)^2 = _
  have hd := row_pos hb hn i
  have hr' : 0 < r := by linarith
  field_simp
  ring

/-- The cross terms between distinct rows at the pair of columns `k,j`. -/
def gramCross (C : Mat n) (r : ℝ) (k j : Fin n) : ℝ :=
  (gram C r k j)^2 - ∑ i, (C i k * (r / row C i) * C i j)^2

/-- The total contribution of the off-diagonal cross terms to column `j`. -/
def E (C : Mat n) (r : ℝ) (j : Fin n) : ℝ :=
  ∑ k ∈ univ.erase j, gramCross C r k j

theorem gramCross_nonneg (hb : Binary C) (hr : 3 ≤ r) (k j : Fin n) :
    0 ≤ gramCross C r k j := by
  rw [gramCross, gram_apply, sub_nonneg]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => gram_term_nonneg hb hr i k j

theorem E_nonneg (hb : Binary C) (hr : 3 ≤ r) (j : Fin n) : 0 ≤ E C r j :=
  sum_nonneg fun k _ => gramCross_nonneg hb hr k j

private theorem two_mul_le_cross (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    {i l : Fin n} (hil : i ≠ l) :
    2 * a i * a l ≤ (∑ x, a x)^2 - ∑ x, (a x)^2 := by
  have hl : l ∈ univ.erase i := mem_erase.mpr ⟨hil.symm, mem_univ l⟩
  have hs : 0 ≤ ∑ x ∈ (univ.erase i).erase l, a x := sum_nonneg (fun x _ => ha x)
  have hsq : ∑ x ∈ (univ.erase i).erase l, (a x)^2 ≤
      (∑ x ∈ (univ.erase i).erase l, a x)^2 :=
    sum_sq_le_sq_sum_of_nonneg (fun x _ => ha x)
  rw [← add_sum_erase _ a (mem_univ i), ← add_sum_erase _ a hl,
    ← add_sum_erase _ (fun x => (a x)^2) (mem_univ i),
    ← add_sum_erase _ (fun x => (a x)^2) hl]
  nlinarith only [hsq, mul_nonneg (add_nonneg (ha i) (ha l)) hs]

/-- Two distinct common rows already contribute both ordered cross terms. -/
theorem E_ge_pair (hb : Binary C) (hr : 3 ≤ r) {j k i l : Fin n}
    (hjk : j ≠ k) (hil : i ≠ l)
    (hij : C i j = 1) (hik : C i k = 1) (hlj : C l j = 1) (hlk : C l k = 1) :
    2 * (r / row C i) * (r / row C l) ≤ E C r j := by
  calc
    _ ≤ gramCross C r k j := by
      rw [gramCross, gram_apply]
      simpa only [hij, hik, hlj, hlk, one_mul, mul_one] using
        two_mul_le_cross (fun x => C x k * (r / row C x) * C x j)
          (fun x => gram_term_nonneg hb hr x k j) hil
    _ ≤ _ := single_le_sum (fun x _ => gramCross_nonneg hb hr x j)
      (mem_erase.mpr ⟨hjk.symm, mem_univ k⟩)

/-- In particular the loss is at least two if the two common rows have degree `r`. -/
theorem two_le_E (hb : Binary C) (hr : 3 ≤ r) {j k i l : Fin n}
    (hjk : j ≠ k) (hil : i ≠ l)
    (hij : C i j = 1) (hik : C i k = 1) (hlj : C l j = 1) (hlk : C l k = 1)
    (hi : row C i = r) (hl : row C l = r) : 2 ≤ E C r j := by
  have hr' : r ≠ 0 := by linarith
  simpa only [hi, hl, div_self hr', mul_one] using E_ge_pair hb hr hjk hil hij hik hlj hlk

/-- Sum the squares of the individual row contributions before adding cross terms. -/
private theorem sum_offdiag (hb : Binary C) (hn : C.det ≠ 0) (r : ℝ) (j : Fin n) :
    ∑ k ∈ univ.erase j, ∑ i, (C i k * (r / row C i) * C i j)^2 =
      (r - 2) * gram C r j j + col C j - U C r j := by
  rw [sum_comm, gram_diag hb, col, U, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ k ∈ univ.erase j, C i k * ((r / row C i)^2 * C i j) := by
      refine sum_congr rfl fun k _ => ?_
      rcases hb i k with hk | hk <;> rcases hb i j with hj | hj <;> simp [hk, hj]
    _ = _ := by
      rw [← Finset.sum_mul, sum_erase_eq_sub (mem_univ j)]
      change (row C i - C i j) * _ = _
      rcases hb i j with h | h
      · simp [h]
      · rw [h]
        have hd := row_pos hb hn i
        field_simp
        ring

theorem sq_eq (hb : Binary C) (hn : C.det ≠ 0) (r : ℝ) (j : Fin n) :
    sq (gram C r) (r - 1) j = Q r (gram C r j j) (col C j) - U C r j + E C r j := by
  calc
    _ = (gram C r j j - (r - 1))^2 + ∑ k ∈ univ.erase j, (gram C r k j)^2 := by
      rw [sq, ← add_sum_erase _ _ (mem_univ j), ite_eq_left rfl]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [ite_eq_right (mem_erase.mp hk).1, sub_zero]
    _ = _ := by
      unfold E gramCross
      rw [sum_sub_distrib, sum_offdiag hb hn, Q]
      ring

theorem sq_ge (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) (j : Fin n) :
    Q r (gram C r j j) (col C j) - U C r j ≤ sq (gram C r) (r - 1) j := by
  rw [sq_eq hb hn]
  exact le_add_of_nonneg_right (E_nonneg hb hr j)

end SparseDet
