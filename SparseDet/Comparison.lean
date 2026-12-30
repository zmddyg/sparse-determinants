module

public import SparseDet.Flow
public import SparseDet.Spectral
public import SparseDet.ScalarPath

@[expose] public section

/-!
# From a pointwise resolvent estimate to the logarithmic determinant

A finite interval suffices. The derivative of the scalar logarithmic remainder
along the affine path from a to z is t/a times (z-a)² / shift a t z. The
resulting integral is proved by comparing primitives, including a cubic primitive
which retains the energy from pairs of columns of the prescribed degree.
-/

noncomputable section
open Real Set
namespace SparseDet

variable {n : ℕ}

private theorem primitive_le {F G F' G' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (F' t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt G (G' t) t)
    (h0 : F 0 = G 0)
    (hle : ∀ t ∈ Icc (0:ℝ) 1, F' t ≤ G' t) : F 1 ≤ G 1 := by
  have h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (G - F) ((G' - F') t) t :=
    fun t ht => (hg t ht).sub (hf t ht)
  have hmono : MonotoneOn (G - F) (Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := G' - F') (convex_Icc 0 1)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hle t (interior_subset ht)))
  have hh := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [Pi.sub_apply, h0] using hh

private theorem rem_sum_deriv (a t : ℝ) (x : Fin n → ℝ) (ha : 0 < a)
    (h : ∀ i, 0 < shift a t (x i)) :
    HasDerivAt (fun s => ∑ i, remLog a (shift a s (x i)))
      (t / a * ∑ i, (x i - a)^2 / shift a t (x i)) t := by
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => hasDeriv_shift_rem ha (h i)

private theorem weighted_rem_deriv (a t z q : ℝ) (ha : 0 < a)
    (hz : a < z) (h : 0 < shift a t z) :
    HasDerivAt (fun s => remLog a (shift a s z) / (z-a)^2 * q)
      (t / a * (q / shift a t z)) t := by
  apply (((hasDeriv_shift_rem ha h).div_const ((z-a)^2)).mul_const q).congr_deriv
  have : 0 < z-a := sub_pos.mpr hz
  field_simp

private theorem lower_deriv (a t R P : ℝ) (b q : Fin n → ℝ) (ha : 0 < a)
    (hb : ∀ j, a < b j) (h : ∀ j, 0 < shift a t (b j)) :
    HasDerivAt
      (fun s => (∑ j, remLog a (shift a s (b j)) / (b j-a)^2 * q j)
        + s^3 * (P / (6*a*R^2)))
      (t/a * ((∑ j, q j / shift a t (b j)) + t/2 * (P / R^2))) t := by
  have hd : HasDerivAt (fun s => ∑ j, remLog a (shift a s (b j)) / (b j-a)^2 * q j)
      (t/a * (∑ j, q j / shift a t (b j))) t := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum fun i _ => weighted_rem_deriv a t (b i) (q i) ha (hb i) (h i)
  apply (hd.add (((hasDerivAt_id' t).fun_pow 3).mul_const (P / (6*a*R^2)))).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem comparison (a R P : ℝ) (x b q : Fin n → ℝ)
    (ha : 0 < a) (hx : ∀ i, 0 < x i) (hb : ∀ j, a < b j)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, (∑ j, q j / shift a t (b j)) + t/2 * (P / R^2)
      ≤ ∑ i, (x i - a)^2 / shift a t (x i)) :
    (∑ j, f a (b j) * q j) + P / (6*a*R^2) ≤ ∑ i, remLog a (x i) := by
  have h := primitive_le
    (fun t ht => lower_deriv a t R P b q ha hb
      (fun j => shift_pos ha (ha.trans (hb j)) ht))
    (fun t ht => rem_sum_deriv a t x ha (fun i => shift_pos ha (hx i) ht))
    (by simp [shift, remLog, ha.ne'])
    (fun t ht => mul_le_mul_of_nonneg_left (hp t ht) (div_nonneg ht.1 ha.le))
  simpa [f, shift] using h

theorem log_spectral_bound {C : Mat n} {r : ℝ}
    (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    2 * Real.log |C.det| ≤
    (n : ℝ) * (Real.log (r-1) + 1/(r-1)) + (∑ i, Real.log (row C i / r))
      - (∑ j, f (r-1) (r * col C j) * sq (gram C r) (r-1) j)
      - flow C r / (6 * (r-1) * (r^2)^2) := by
  obtain ⟨W, x, hx, ho, hc, hd, ht, hdet⟩ := spectral_data hb hn hr
  let b := fun j => r * col C j
  let M := gram C r
  have ha : 0 < r-1 := by linarith
  have hcol : ∀ j, r-1 < b j := by
    intro j
    dsimp [b]
    nlinarith [col_one_le hb hn j]
  have h := comparison (r-1) (r^2) (flow C r) x b (sq M (r-1)) ha hx hcol (by
    intro t hmem
    have pp := pointwise M W x b (r-1) t (fun i => shift_pos ha (hx i) hmem)
      (fun j => shift_pos ha (ha.trans (hcol j)) hmem)
      (gram_symm C r) (gram_rowsum hb hn r) ho hc hd
    exact le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (flow_energy hb hn hr hmem)
        (div_nonneg hmem.1 (by norm_num))) _) pp)
  have hsum : (∑ i, remLog (r-1) (x i)) =
      (n:ℝ) * (Real.log (r-1) + 1/(r-1)) - (∑ i, Real.log (x i)) := by
    simp only [remLog, Real.log_div (hx _).ne' ha.ne', Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ht]
    ring
  rw [hsum, hdet] at h
  dsimp [M,b] at h
  linarith only [h]

end SparseDet
