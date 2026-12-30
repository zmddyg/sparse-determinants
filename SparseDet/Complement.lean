module

public import SparseDet.Incidence
public import SparseDet.DenDefs

@[expose] public section

/-! Deleting an isolated incidence design preserves the budget and allows
denominators of the inverse outside the design to be computed on the complement. -/

open Finset
namespace SparseDet

variable {n m : ℕ} {C : Mat n} {r : ℝ} {I S : Finset (Fin n)}

private lemma sum_enumeration {T : Finset (Fin n)} (e : Fin m ≃ ↥T)
    (g : Fin n → ℝ) : (∑ p, g (e p)) = ∑ i ∈ T, g i :=
  (Equiv.sum_comp e (fun i => g i)).trans (sum_attach T g)

private lemma sum_outside (f : Fin m ≃ ↥(Sᶜ)) (g : Fin n → ℝ)
    (hg : ∀ j ∈ S, g j = 0) : (∑ q, g (f q)) = ∑ j, g j := by
  rw [sum_enumeration f g]
  exact sum_subset (subset_univ _) fun j _ hj => hg j (by simpa using hj)

private lemma complement_weight (hIS : IncidenceDesign C r I S)
    (e : Fin m ≃ ↥(Iᶜ)) (f : Fin m ≃ ↥(Sᶜ)) :
    weight (C.submatrix (fun p => ↑(e p)) (fun q => ↑(f q))) + r * S.card = weight C := by
  have hrow (p : Fin m) :
      row (C.submatrix (fun p => ↑(e p)) (fun q => ↑(f q))) p = row C (e p) :=
    sum_outside f (C (e p))
      (fun j hj => hIS.col_isolated j hj (e p) (mem_compl.mp (e p).property))
  have hblock : (∑ i ∈ I, row C i) = r * S.card := by
    calc
      _ = ∑ _ ∈ I, r := sum_congr rfl hIS.row_degree
      _ = _ := by simp [hIS.card_eq, mul_comm]
  unfold weight
  simp_rw [hrow]
  rw [sum_enumeration e (row C), ← hblock, add_comm, sum_add_sum_compl]

/-- Restrict all columns of the original inverse at once. Multiplying by the
complementary submatrix gives the corresponding rows of the identity. -/
private lemma complement_inverse (hn : C.det ≠ 0) (hIS : IncidenceDesign C r I S)
    (e : Fin m ≃ ↥(Iᶜ)) (f : Fin m ≃ ↥(Sᶜ)) (B : Mat m)
    (hB : ∀ p q, B p q = C (e p) (f q)) :
    B.det ≠ 0 ∧ (∀ d : ℕ, Clears B⁻¹ d → ∀ j ∉ S, ∀ i,
      ∃ z : ℤ, (d : ℝ) * C⁻¹ j i = (z : ℝ)) := by
  let u : Fin m → Fin n := fun p => ↑(e p)
  let v : Fin m → Fin n := fun q => ↑(f q)
  let X := C⁻¹.submatrix v id
  let R := (1 : Mat n).submatrix u id
  have hBX : B * X = R := by
    ext p i
    calc
      _ = ∑ q, C (u p) (f q) * C⁻¹ (f q) i := by
        simp only [Matrix.mul_apply, X, Matrix.submatrix_apply, id_eq, hB, u, v]
      _ = ∑ j, C (u p) j * C⁻¹ j i := by
        refine sum_outside f (fun j => C (u p) j * C⁻¹ j i) ?_
        intro j hj
        rw [hIS.col_isolated j hj (u p) (mem_compl.mp (e p).property), zero_mul]
      _ = (C * C⁻¹) (u p) i := Matrix.mul_apply.symm
      _ = _ := by rw [Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hn)]; rfl
  have hu : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
  have hright : B * X.submatrix id u = 1 := by
    ext p q
    calc
      _ = (B * X) p (u q) := by simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      _ = _ := by simp [hBX, R, Matrix.one_apply, hu.eq_iff]
  have hdet : B.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hright
    simp [Matrix.det_mul, hz] at he
  have hX : X = B⁻¹ * R := by
    rw [← hBX, Matrix.nonsing_inv_mul_cancel_left B X (isUnit_iff_ne_zero.mpr hdet)]
  refine ⟨hdet, ?_⟩
  intro d hd j hj i
  obtain ⟨p, hp⟩ := f.surjective ⟨j, mem_compl.mpr hj⟩
  have hp' : v p = j := congrArg Subtype.val hp
  rw [← hp']
  change ∃ z : ℤ, (d : ℝ) * X p i = (z : ℝ)
  rw [hX, Matrix.mul_apply, Finset.mul_sum]
  choose z hz using hd p
  refine ⟨∑ q, if u q = i then z q else 0, ?_⟩
  rw [Int.cast_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, hz]
  simp [R, Matrix.one_apply, mul_ite]

/-- An isolated plane can be removed before bounding the inverse denominators
of the remaining rows. The complement may have order zero. -/
theorem plane_complement (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (hw : weight C ≤ r * ↑n) (hIS : IncidenceDesign C r I S) :
    ∃ (m : ℕ) (B : Mat m), m < n ∧ (m : ℝ) + V r = ↑n ∧ Binary B ∧
      B.det ≠ 0 ∧ weight B ≤ r * ↑m ∧
      (∀ d : ℕ, Clears B⁻¹ d → ∀ j ∉ S, ∀ i, ∃ z : ℤ, (d : ℝ) * C⁻¹ j i = (z : ℝ)) := by
  let m := n - S.card
  have hS : S.card ≤ n := by simpa using card_le_univ S
  have hsum : (m : ℝ) + S.card = ↑n := by exact_mod_cast Nat.sub_add_cancel hS
  have hsize := (hIS.planeBlock hb hr).1
  have hpos : 0 < V r := by unfold V; nlinarith [sq_nonneg (r-1)]
  have hlt : m < n := by exact_mod_cast (show (m : ℝ) < ↑n by linarith)
  let e := (equivFinOfCardEq (show (Iᶜ).card = m by simp [card_compl, hIS.card_eq, m])).symm
  let f := (equivFinOfCardEq (show (Sᶜ).card = m by simp [card_compl, m])).symm
  let B : Mat m := C.submatrix (fun p => ↑(e p)) (fun q => ↑(f q))
  obtain ⟨hdet, hclear⟩ := complement_inverse hn hIS e f B (fun _ _ => rfl)
  refine ⟨m, B, hlt, hsize ▸ hsum, fun p q => hb (e p) (f q), hdet, ?_, hclear⟩
  have hwB : weight B + r * S.card = weight C := complement_weight hIS e f
  rw [← hsum, mul_add] at hw
  linarith

end SparseDet
