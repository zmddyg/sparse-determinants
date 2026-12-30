module

public import SparseDet.Spectral
public import SparseDet.LocalPlane

@[expose] public section

/-! The determinant and total weight of a union of projective plane components. -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

private theorem plane_good (hp : ∀ j, OnPlane C r j) (j : Fin n) : Good C r j := by
  obtain ⟨S, hj, hS⟩ := hp j
  exact hS.2.1 j hj

theorem plane_weight (_hb : Binary C) (_hr : 3 ≤ r) (hp : ∀ j, OnPlane C r j) :
    weight C = r * ↑n := by
  rw [← sum_col]
  simp [fun j => (plane_good hp j).1, mul_comm]

/-- Each column of the centered matrix is the indicator of its block, so
    squaring adds exactly `V r` copies of the same column. -/
private theorem plane_square (hb : Binary C) (hr : 3 ≤ r) (hp : ∀ j, OnPlane C r j) :
    let H := gram C r - (r - 1) • (1 : Mat n)
    H * H = V r • H := by
  intro H
  ext k j
  obtain ⟨S, hj, hS⟩ := hp j
  have hcol (l : Fin n) (hl : l ∈ S) (i : Fin n) :
      H i l = if i ∈ S then 1 else 0 := by
    have he := good_centered_of_good hb hr (hS.2.1 l hl) i
    simpa only [H, centered, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, hS.2.2 l hl i] using he
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∑ _i ∈ S, H k j := by
      rw [← univ_inter S, ← sum_ite_mem]
      refine sum_congr rfl fun i _ => ?_
      rw [hcol j hj i]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left hi, mul_one, hcol i hi k, hcol j hj k]
      · simp [hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul, hS.1]

/-- Diagonalize the polynomial identity before assuming nonsingularity. -/
private theorem plane_spectrum (hb : Binary C) (hr : 3 ≤ r) (hp : ∀ j, OnPlane C r j) :
    ∃ x : Fin n → ℝ, (∀ i, x i = r - 1 ∨ x i = r^2) ∧
      C.det * C.det = ∏ i, x i ∧ (∑ i, x i) = ↑n * r := by
  have h : (gram C r).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial, gram_symm]
  let x := h.eigenvalues
  refine ⟨x, ?_, ?_, ?_⟩
  · let φ := Unitary.conjStarAlgAut ℝ (Mat n) (star h.eigenvectorUnitary)
    have hφ : φ (gram C r) = diagonal x := h.conjStarAlgAut_star_eigenvectorUnitary
    let H := gram C r - (r - 1) • (1 : Mat n)
    have hd : φ H = diagonal (fun i => x i - (r - 1)) := by
      unfold H
      rw [map_sub, hφ, map_smul, map_one, ← diagonal_one, ← diagonal_smul, diagonal_sub]
      simp
    have hs : φ (H * H) = φ (V r • H) := congrArg φ (plane_square hb hr hp)
    rw [map_mul, map_smul, hd, diagonal_mul_diagonal] at hs
    intro i
    have hi := congrArg (fun A : Mat n => A i i) hs
    simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, V] at hi
    rw [← sub_eq_zero, ← sub_eq_zero (a := x i) (b := r^2), ← mul_eq_zero]
    nlinarith only [hi]
  · have hgram : gram C r = Cᵀ * C := by
      ext j k
      rw [good_gram_eq hb hr (plane_good hp j), Matrix.mul_apply]
      simp only [transpose_apply]
    have hd : (gram C r).det = ∏ i, x i := h.det_eq_prod_eigenvalues
    rwa [hgram, det_mul, det_transpose] at hd
  · have ht : (gram C r).trace = ∑ i, x i := h.trace_eq_sum_eigenvalues
    rw [← ht, Matrix.trace]
    simp [Matrix.diag_apply, fun i => good_gram_diag hb hr (plane_good hp i)]

private theorem plane_eigen_ne_zero (hr : 3 ≤ r) {z : ℝ} (hz : z = r - 1 ∨ z = r^2) :
    z ≠ 0 := by
  rcases hz with rfl | rfl <;> nlinarith

theorem plane_nonsingular (hb : Binary C) (hr : 3 ≤ r) (hp : ∀ j, OnPlane C r j) :
    C.det ≠ 0 := by
  obtain ⟨x, hx, hd, _⟩ := plane_spectrum hb hr hp
  have h : C.det * C.det ≠ 0 := by
    rw [hd]
    exact prod_ne_zero_iff.mpr fun i _ => plane_eigen_ne_zero hr (hx i)
  exact (mul_ne_zero_iff.mp h).1

/-- On the two possible eigenvalues the logarithm agrees with its secant line. -/
private theorem plane_log_line (hr : 3 ≤ r) {z : ℝ} (hz : z = r - 1 ∨ z = r^2) :
    Real.log z = Real.log (r - 1) + (z - (r - 1)) * (Real.log (r^2 / (r-1)) / V r) := by
  rcases hz with rfl | rfl
  · simp
  · have hv : V r ≠ 0 := by unfold V; nlinarith
    rw [show r^2 - (r-1) = V r from rfl, mul_div_cancel₀ _ hv,
      Real.log_div (by nlinarith) (by linarith)]
    ring

theorem plane_log_eq (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (hp : ∀ j, OnPlane C r j) : Real.log |C.det| = (n : ℝ) * ell r := by
  obtain ⟨x, hx, hd, ht⟩ := plane_spectrum hb hr hp
  have hlog : Real.log C.det + Real.log C.det = ∑ i, Real.log (x i) := by
    rw [← Real.log_mul hn hn, hd, Real.log_prod (fun i _ => plane_eigen_ne_zero hr (hx i))]
  simp_rw [fun i => plane_log_line hr (hx i)] at hlog
  rw [sum_add_distrib, ← Finset.sum_mul, sum_sub_distrib, ht] at hlog
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlog
  rw [Real.log_abs, ell]
  linarith only [hlog]

end SparseDet
