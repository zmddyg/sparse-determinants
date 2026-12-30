module

public import SparseDet.DenDefs

@[expose] public section

/-! Integral adjugates and common denominators of inverse matrices. -/

namespace SparseDet

/-- Clearing the inverse by the absolute determinant works for either sign
of the determinant. Both the determinant and the cofactors are integral. -/
theorem det_clears {n : ℕ} {C : Mat n} (hb : Binary C) (hn : C.det ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ Clears C⁻¹ d ∧ (d : ℝ) = |C.det| := by
  let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if C i j = 1 then 1 else 0
  have hZ : (Int.castRingHom ℝ).mapMatrix Z = C := by
    ext i j
    change (Z i j : ℝ) = C i j
    rcases hb i j with h | h <;> simp [Z, h]
  have hdet : (Z.det : ℝ) = C.det := by
    rw [← hZ]
    exact (Int.castRingHom ℝ).map_det Z
  have hd : (Z.det.natAbs : ℝ) = |C.det| := by
    rw [Nat.cast_natAbs, Int.cast_abs, hdet]
  refine ⟨Z.det.natAbs, (Nat.cast_pos (α := ℝ)).mp ?_, ?_, hd⟩
  · rw [hd]
    exact abs_pos.mpr hn
  intro i j
  have hadj : (Z.adjugate i j : ℝ) = C.adjugate i j := by
    have h := (Int.castRingHom ℝ).map_adjugate Z
    rw [hZ] at h
    exact congrArg (fun A : Mat n => A i j) h
  have he : C.det * C⁻¹ i j = (Z.adjugate i j : ℝ) := by
    rw [hadj, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hd]
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨-Z.adjugate i j, by rw [abs_of_neg h, neg_mul, he, Int.cast_neg]⟩
  · exact ⟨Z.adjugate i j, by rw [abs_of_pos h, he]⟩

/-- Any positive clearing integer bounds the least positive one. -/
theorem leastDen_exists {n : ℕ} {A : Mat n} {d : ℕ} (hd : 0 < d) (hc : Clears A d) :
    ∃ e : ℕ, IsLeastDen A e ∧ e ≤ d := by
  classical
  have h : ∃ e : ℕ, 0 < e ∧ Clears A e := ⟨d, hd, hc⟩
  exact ⟨Nat.find h, ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ he hc' => Nat.find_min' h ⟨he, hc'⟩⟩, Nat.find_min' h ⟨hd, hc⟩⟩

end SparseDet
