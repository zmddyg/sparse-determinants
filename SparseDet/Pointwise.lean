module

public import SparseDet.Definitions

@[expose] public section

/-! The diagonal comparison with its Dirichlet energy, before integration. -/

noncomputable section
namespace SparseDet

variable {n : ℕ}

private def projected (W : Mat n) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, W j i * z j

private lemma expand_projected (W : Mat n) (z u : Fin n → ℝ) :
    (∑ i, u i * projected W z i) = ∑ j, (∑ i, u i * W j i) * z j := by
  simp only [projected, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Apply a scalar affine function of the eigenvalues in the original basis. -/
private lemma affine_apply (M W : Mat n) (x z u : Fin n → ℝ) (p q : ℝ)
    (hu : ∀ i, u i = p + q * x i)
    (ho : ∀ j k, ∑ i, W j i * W k i = if j = k then 1 else 0)
    (hd : ∀ j k, ∑ i, W j i * x i * W k i = M j k) (k : Fin n) :
    (∑ i, u i * W k i * projected W z i) = p * z k + q * ∑ j, M k j * z j := by
  have h (j : Fin n) :
      (∑ i, u i * W k i * W j i) = p * (if k = j then 1 else 0) + q * M k j := by
    rw [← ho k j, ← hd k j, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu]
    ring
  rw [expand_projected]
  simp_rw [h]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp [ite_mul]

private lemma laplacian_form (M : Mat n) (b z : Fin n → ℝ)
    (hs : ∀ j l, M j l = M l j) (hrow : ∀ j, ∑ l, M j l = b j) :
    (∑ j, ∑ l, M j l * (z j - z l)^2) =
      2 * ((∑ j, b j * z j^2) - ∑ j, (∑ l, M j l * z l) * z j) := by
  have hr : (∑ j, ∑ l, M j l * z j^2) = ∑ j, b j * z j^2 := by
    simp_rw [← Finset.sum_mul, hrow]
  have hc : (∑ j, ∑ l, M j l * z l^2) = ∑ j, b j * z j^2 := by
    rw [Finset.sum_comm, ← hr]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hs l j]
  calc
    _ = (∑ j, ∑ l, M j l * z j^2) + (∑ j, ∑ l, M j l * z l^2) -
        2 * (∑ j, (∑ l, M j l * z l) * z j) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by rw [hr, hc]; ring

private lemma shifted_form (M W : Mat n) (x b z : Fin n → ℝ) (a t : ℝ)
    (hs : ∀ j l, M j l = M l j) (hrow : ∀ j, ∑ l, M j l = b j)
    (ho : ∀ j k, ∑ i, W j i * W k i = if j = k then 1 else 0)
    (hd : ∀ j k, ∑ i, W j i * x i * W k i = M j k) :
    (∑ i, shift a t (x i) * (projected W z i)^2) =
      (∑ j, shift a t (b j) * (z j)^2) - t / 2 * ∑ j, ∑ l, M j l * (z j - z l)^2 := by
  calc
    _ = ∑ j, (∑ i, shift a t (x i) * projected W z i * W j i) * z j := by
      simpa only [pow_two, mul_assoc] using
        expand_projected W z (fun i => shift a t (x i) * projected W z i)
    _ = ∑ j, ((a - t*a) * z j + t * ∑ l, M j l * z l) * z j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← affine_apply M W x z (fun i => shift a t (x i)) (a-t*a) t
        (by intro i; unfold shift; ring) ho hd j]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ j, shift a t (b j) * (z j)^2) -
        t * (∑ j, (b j * z j^2 - (∑ l, M j l * z l) * z j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold shift
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, laplacian_form M b z hs hrow]
      ring

private lemma square_bound (x w z d : ℝ) (hd : 0 < d) :
    2 * (x * w * z) - d * z^2 ≤ x^2 / d * w^2 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith only [sq_nonneg (x * w - d * z)]

/-- In row `k`, use the diagonal inverse applied to the centered row as a trial vector. -/
private lemma pointwise_row (M W : Mat n) (x b : Fin n → ℝ) (a t : ℝ)
    (hx : ∀ i, 0 < shift a t (x i)) (hb : ∀ j, 0 < shift a t (b j))
    (hs : ∀ j l, M j l = M l j) (hrow : ∀ j, ∑ l, M j l = b j)
    (ho : ∀ j k, ∑ i, W j i * W k i = if j = k then 1 else 0)
    (hd : ∀ j k, ∑ i, W j i * x i * W k i = M j k) (k : Fin n) :
    (∑ j, (centered M a k j)^2 / shift a t (b j)) + t / 2 * (∑ j, ∑ l, M j l *
      (centered M a k j / shift a t (b j) - centered M a k l / shift a t (b l))^2) ≤
    ∑ i, (x i - a)^2 / shift a t (x i) * (W k i)^2 := by
  let z (j : Fin n) := centered M a k j / shift a t (b j)
  have hlin : (∑ i, (x i - a) * W k i * projected W z i) =
      ∑ j, (centered M a k j)^2 / shift a t (b j) := by
    rw [affine_apply M W x z (fun i => x i - a) (-a) 1 (by intro i; ring) ho hd k]
    calc
      _ = ∑ j, centered M a k j * z j := by
        simp [centered, sub_mul, Finset.sum_sub_distrib, ite_mul]
        ring
      _ = _ := by simp only [z, pow_two, ← mul_div_assoc]
  have hdiag : (∑ j, shift a t (b j) * (z j)^2) =
      ∑ j, (centered M a k j)^2 / shift a t (b j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [z]
    have := hb j
    field_simp
  calc
    _ = 2 * (∑ i, (x i - a) * W k i * projected W z i) -
        (∑ i, shift a t (x i) * (projected W z i)^2) := by
      rw [hlin, shifted_form M W x b z a t hs hrow ho hd, hdiag]
      dsimp [z]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => square_bound _ _ _ _ (hx i)

/-- The inverse comparison with the energy from all ordered pairs of columns.
The hypotheses on the shifts suffice even at the endpoints of the interpolation. -/
theorem pointwise (M W : Mat n) (x b : Fin n → ℝ) (a t : ℝ)
    (hx : ∀ i, 0 < shift a t (x i)) (hb : ∀ j, 0 < shift a t (b j))
    (hs : ∀ j l, M j l = M l j) (hrow : ∀ j, ∑ l, M j l = b j)
    (ho : ∀ j k, ∑ i, W j i * W k i = if j = k then 1 else 0)
    (hc : ∀ i, ∑ k, (W k i)^2 = 1)
    (hd : ∀ j k, ∑ i, W j i * x i * W k i = M j k) :
    (∑ j, sq M a j / shift a t (b j)) + t / 2 * energy M b a t ≤
      ∑ i, (x i - a)^2 / shift a t (x i) := by
  have hsquares : (∑ k, ∑ j, (centered M a k j)^2 / shift a t (b j)) =
      ∑ j, sq M a j / shift a t (b j) := by
    rw [Finset.sum_comm]
    simp only [sq, centered, Finset.sum_div]
  have henergy : (∑ k, ∑ j, ∑ l, M j l *
      (centered M a k j / shift a t (b j) - centered M a k l / shift a t (b l))^2) =
      energy M b a t := by
    rw [Finset.sum_comm, energy]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hnorm : (∑ k, ∑ i, (x i - a)^2 / shift a t (x i) * (W k i)^2) =
      ∑ i, (x i - a)^2 / shift a t (x i) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hc, mul_one]
  rw [← hsquares, ← henergy, ← hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => pointwise_row M W x b a t hx hb hs hrow ho hd k

end SparseDet
