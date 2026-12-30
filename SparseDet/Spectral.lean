module

public import SparseDet.Gram

@[expose] public section

/-! Orthogonal diagonalization and the log determinant of the row-normalized Gram matrix. -/

noncomputable section
open Matrix Finset
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

open scoped ComplexOrder in
private theorem gram_posDef (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    (gram C r).PosDef := by
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hn)
  have hd : (diagonal fun i => r / row C i).PosDef :=
    PosDef.diagonal fun i => div_pos (by linarith) (row_pos hb hn i)
  rw [gram, ← Matrix.conjTranspose_eq_transpose_of_trivial C]
  exact hd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)

private theorem log_det_gram (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    Real.log (gram C r).det = 2 * Real.log |C.det| - ∑ i, Real.log (row C i / r) := by
  have hd (i : Fin n) : r / row C i ≠ 0 :=
    (div_pos (by linarith : 0 < r) (row_pos hb hn i)).ne'
  have hp : (∏ i, r / row C i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hd i
  have hs : (∑ i, Real.log (r / row C i)) = -∑ i, Real.log (row C i / r) := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Real.log_inv, inv_div]
  rw [gram, det_mul, det_mul, det_transpose, det_diagonal,
    Real.log_mul (mul_ne_zero hn hp) hn, Real.log_mul hn hp,
    Real.log_prod (fun i _ => hd i), hs, Real.log_abs]
  ring

/-- The Gram eigenbasis, with the trace and log determinant expressed in the original data. -/
theorem spectral_data (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    ∃ (W : Mat n) (x : Fin n → ℝ),
      (∀ i, 0 < x i) ∧
      (∀ j k, ∑ i, W j i * W k i = if j = k then 1 else 0) ∧
      (∀ i, ∑ k, (W k i)^2 = 1) ∧
      (∀ j k, ∑ i, W j i * x i * W k i = gram C r j k) ∧
      ((∑ i, x i) = ↑n * r) ∧
      ((∑ i, Real.log (x i)) = 2 * Real.log |C.det| - ∑ i, Real.log (row C i / r)) := by
  have hp := gram_posDef hb hn hr
  have h := hp.isHermitian
  let W : Mat n := h.eigenvectorUnitary
  let x : Fin n → ℝ := h.eigenvalues
  have hx : ∀ i, 0 < x i := hp.eigenvalues_pos
  refine ⟨W, x, hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    have hw : W * star W = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_apply, Matrix.one_apply] using
      congrArg (fun A : Mat n => A j k) hw
  · intro i
    have hw : star W * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_apply, Matrix.one_apply_eq, pow_two] using
      congrArg (fun A : Mat n => A i i) hw
  · intro j k
    have hdiag : gram C r = W * diagonal x * star W := h.spectral_theorem
    have he : (W * diagonal x * star W) j k = gram C r j k :=
      congrArg (fun A : Mat n => A j k) hdiag.symm
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_apply] at he
    simpa only [mul_diagonal, transpose_apply] using he
  · have ht : (gram C r).trace = ∑ i, x i := h.trace_eq_sum_eigenvalues
    exact ht.symm.trans (gram_trace hb hn r)
  · have hd : (gram C r).det = ∏ i, x i := h.det_eq_prod_eigenvalues
    rw [← Real.log_prod (fun i _ => (hx i).ne'), ← hd]
    exact log_det_gram hb hn hr

end SparseDet
