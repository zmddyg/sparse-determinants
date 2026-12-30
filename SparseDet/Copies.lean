module

public import SparseDet.Loss

@[expose] public section

/-! Disjoint copies of a symmetric incidence relation on a finite set. -/

noncomputable section
open Finset
open scoped Classical
namespace SparseDet

/-- Index the rows and columns by a copy number and a point. Each column
    belongs to the isolated plane block with its own copy number. -/
theorem copies_plane {P : Type} [Fintype P] {r : ℝ} (t : ℕ) (R : P → P → Prop)
    (hs : ∀ i j, R i j ↔ R j i)
    (hrow : ∀ i, (∑ j, if R i j then (1 : ℝ) else 0) = r)
    (hp : ∀ i j, i ≠ j → ∃! k, R k i ∧ R k j)
    (hsize : (Fintype.card P : ℝ) = V r) (hr : 3 ≤ r) :
    ∃ C : Mat (t * Fintype.card P), Binary C ∧ ∀ j, OnPlane C r j := by
  let m := t * Fintype.card P
  let e : Fin m ≃ Fin t × P := Fintype.equivOfCardEq (by simp [m])
  let C : Mat m := Matrix.of fun i j =>
    if (e i).1 = (e j).1 ∧ R (e i).2 (e j).2 then 1 else 0
  have hb : Binary C := by
    intro i j
    simp only [C, Matrix.of_apply]
    split <;> simp
  have hentry (i j : Fin m) : C i j = 1 ↔ (e i).1 = (e j).1 ∧ R (e i).2 (e j).2 := by
    simp [C]
  have hd (i : Fin m) : row C i = r := by
    let w (x : Fin t × P) := if (e i).1 = x.1 ∧ R (e i).2 x.2 then (1 : ℝ) else 0
    calc
      _ = ∑ x, w x := e.sum_comp w
      _ = _ := by
        rw [Fintype.sum_prod_type, sum_eq_single (e i).1]
        · simpa [w] using hrow (e i).2
        · intro k _ hk
          simp [w, hk.symm]
        · simp
  have hc (j : Fin m) : col C j = r := by
    refine Eq.trans ?_ (hd j)
    refine sum_congr rfl fun i _ => ?_
    exact if_congr (and_congr eq_comm (hs (e i).2 (e j).2)) rfl rfl
  have hdiff {j k : Fin m} (he : (e j).1 = (e k).1) (hne : j ≠ k) :
      (e j).2 ≠ (e k).2 := fun h => hne (e.injective (Prod.ext he h))
  have hg (j : Fin m) : Good C r j := by
    refine ⟨hc j, fun i _ => hd i, ?_⟩
    intro k hjk i l hij hik hlj hlk
    rw [hentry] at hij hik hlj hlk
    have hu := hp _ _ (hdiff (hij.1.symm.trans hik.1) hjk)
    exact e.injective (Prod.ext (hij.1.trans hlj.1.symm)
      (hu.unique ⟨hij.2, hik.2⟩ ⟨hlj.2, hlk.2⟩))
  have ht (j k : Fin m) : Touch C j k ↔ (e j).1 = (e k).1 := by
    constructor
    · rintro ⟨i, hij, hik⟩
      exact ((hentry i j).mp hij).1.symm.trans ((hentry i k).mp hik).1
    · intro he
      by_cases hjk : j = k
      · subst k
        by_contra h
        have hz : col C j = 0 := sum_eq_zero fun i _ =>
          (hb i j).resolve_right fun hij => h ⟨i, hij, hij⟩
        linarith [hc j]
      · obtain ⟨p, ⟨hj, hk⟩, _⟩ := hp _ _ (hdiff he hjk)
        refine ⟨e.symm ((e j).1, p), ?_, ?_⟩
        · rw [hentry, e.apply_symm_apply]
          exact ⟨rfl, hj⟩
        · rw [hentry, e.apply_symm_apply]
          exact ⟨he, hk⟩
  refine ⟨C, hb, fun j => ?_⟩
  let f : P → Fin m := fun p => e.symm ((e j).1, p)
  let S := univ.image f
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd (e.symm.injective h)
  have hm (k : Fin m) : k ∈ S ↔ (e j).1 = (e k).1 := by
    simp only [S, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      simp [f]
    · intro he
      refine ⟨(e k).2, e.injective ?_⟩
      rw [show f (e k).2 = e.symm ((e j).1, (e k).2) from rfl, e.apply_symm_apply]
      exact Prod.ext he rfl
  refine ⟨S, (hm j).mpr rfl, ?_, fun k _ => hg k, ?_⟩
  · rw [show S.card = Fintype.card P from (card_image_of_injective _ hi).trans card_univ]
    exact hsize
  · intro k hk l
    rw [ht, hm l, (hm k).mp hk]

end SparseDet
