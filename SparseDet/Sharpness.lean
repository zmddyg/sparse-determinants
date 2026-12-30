module

public import SparseDet.Paper
public import SparseDet.FieldPlane
public import SparseDet.Copies
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Sharpness at multiples of a finite plane order

The construction is in finite-field coordinates. It does not require enumeration
of matrices or a numerical determinant calculation.
-/

noncomputable section
open Real
open scoped Classical
namespace SparseDet

/-- Any finite field and any number of plane copies give equality. -/
theorem field_sharp (K : Type) [Field K] [Fintype K] (t n : ℕ)
    (hn : n = t * (Fintype.card K ^ 2 + Fintype.card K + 1)) :
    ∃ C : Mat n, Binary C ∧ weight C = ((Fintype.card K:ℝ) + 1) * n ∧
      |C.det| = exp ((n:ℝ) * ell ((Fintype.card K:ℝ)+1)) ∧
      ∀ A : Mat n, Binary A → weight A ≤ ((Fintype.card K:ℝ)+1) * n → |A.det| ≤ |C.det| := by
  have hQ : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hr : 3 ≤ (Fintype.card K:ℝ) + 1 := by
    have : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
    linarith
  have hcard : Fintype.card (PlaneIndex K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
    simp only [PlaneIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
    ring
  have hv : (Fintype.card (PlaneIndex K) : ℝ) = V ((Fintype.card K:ℝ) + 1) := by
    rw [hcard, V]
    push_cast
    ring
  rw [← hcard] at hn
  subst n
  obtain ⟨C,hb,hp⟩ := copies_plane t (Incident (K:=K)) incident_symm incident_count
    (fun _ _ h => incident_unique h) hv hr
  have hw := plane_weight hb hr hp
  have hd := (budget_equality_iff hb hr hw.le).mpr hp
  refine ⟨C,hb,hw,hd,?_⟩
  intro A ha hwa
  exact (budget_bound ha hr hwa).trans hd.symm.le

/-- Exact extremum at density eighteen, witnessed by two planes over the field of
seventeen elements. The upper bound allows arbitrary row and column sums. -/
theorem exact_614 :
    IsGreatest {x : ℝ | ∃ C : Matrix (Fin 614) (Fin 614) ℝ,
      (∀ i j, C i j = 0 ∨ C i j = 1) ∧ (∑ i, ∑ j, C i j) ≤ 11052 ∧ x = |C.det|}
      (((18:ℝ) * 17^153)^2) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hp := field_sharp (ZMod 17) 2 614 (by rw [ZMod.card]; decide)
  rw [ZMod.card] at hp
  have he : exp (((614:ℕ):ℝ) * ell (((17:ℕ):ℝ)+1)) = ((18:ℝ)*17^153)^2 := by
    rw [budget_rpow 614 (by norm_num)]
    rw [show ((17:ℕ):ℝ)+1 = 18 by norm_num,
      show (V 18 - 1)/2 = ((153:ℕ):ℝ) by norm_num [V],
      show ((614:ℕ):ℝ)/V 18 = ((2:ℕ):ℝ) by norm_num [V],
      Real.rpow_natCast, Real.rpow_natCast]
    rw [show (18:ℝ)-1=17 by norm_num]
  obtain ⟨C,hb,hw,hd,hmax⟩ := hp
  have count : (((17:ℕ):ℝ)+1) * ((614:ℕ):ℝ) = 11052 := by norm_num
  rw [count] at hw hmax
  rw [he] at hd
  refine ⟨⟨C,hb,hw.le,hd.symm⟩,?_⟩
  rintro x ⟨A,ha,hwA,rfl⟩
  exact (hmax A ha hwA).trans hd.le

end SparseDet
