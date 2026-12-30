module

public import SparseDet.LocalPlane

@[expose] public section

/-! An isolated projective plane as a finite incidence design.

The rows in `I` are lines and the columns in `S` are points. The proof of the
dual intersection axiom counts incidences and does not require nonsingularity.
-/

noncomputable section
open Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ} {I S : Finset (Fin n)}

/-- The two incidence axioms and all degree, size and isolation conditions,
    expressed directly in terms of the entries and sums of the matrix. -/
structure IncidenceDesign (C : Mat n) (r : ℝ) (I S : Finset (Fin n)) : Prop where
  card_eq : I.card = S.card
  size : (S.card : ℝ) = r^2 - r + 1
  row_isolated : ∀ i ∈ I, ∀ j ∉ S, C i j = 0
  col_isolated : ∀ j ∈ S, ∀ i ∉ I, C i j = 0
  row_degree : ∀ i ∈ I, row C i = r
  col_degree : ∀ j ∈ S, col C j = r
  col_pair : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∃! i, i ∈ I ∧ C i j = 1 ∧ C i k = 1
  row_pair : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∃! j, j ∈ S ∧ C i j = 1 ∧ C l j = 1

/-- For a fixed row `i`, each other row contributes at most one common column.
    The sum of the contributions is `r² - r = |I| - 1`, so every contribution is one. -/
private theorem dual_intersection (hb : Binary C) (hp : PlaneBlock C r S)
    (hc : I.card = S.card) (hrow : ∀ i ∈ I, ∑ j ∈ S, C i j = r)
    (hcol : ∀ j ∈ S, ∑ i ∈ I, C i j = r) (i : Fin n) (hi : i ∈ I) :
    ∀ l ∈ I, i ≠ l → ∃! j, j ∈ S ∧ C i j = 1 ∧ C l j = 1 := by
  let common := fun l => S.filter (fun j => C i j = 1 ∧ C l j = 1)
  have hcount (l : Fin n) : ∑ j ∈ S, C i j * C l j = ((common l).card : ℝ) := by
    calc
      _ = ∑ j ∈ S, if C i j = 1 ∧ C l j = 1 then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rcases hb i j with h | h <;> rcases hb l j with g | g <;> simp [h, g]
      _ = _ := by rw [← sum_filter]; simp [common]
  have hle : ∀ l ∈ I.erase i, ∑ j ∈ S, C i j * C l j ≤ (1 : ℝ) := by
    intro l hl
    rw [hcount]
    norm_cast
    refine card_le_one_iff.mpr ?_
    intro j k hj hk
    obtain ⟨hjS, hij, hlj⟩ := mem_filter.mp hj
    obtain ⟨_, hik, hlk⟩ := mem_filter.mp hk
    by_contra hjk
    exact (mem_erase.mp hl).1 ((hp.2.1 j hjS).2.2 k hjk l i hlj hlk hij hik)
  have hdiag : ∑ j ∈ S, C i j * C i j = r := by
    refine Eq.trans (sum_congr rfl ?_) (hrow i hi)
    intro j _
    rcases hb i j with h | h <;> simp [h]
  have htotal : ∑ l ∈ I.erase i, ∑ j ∈ S, C i j * C l j =
      ∑ _ ∈ I.erase i, (1 : ℝ) := by
    rw [sum_erase_eq_sub hi, sum_erase_eq_sub hi, hdiag, sum_comm]
    calc
      _ = (∑ j ∈ S, C i j) * r - r := by
        rw [Finset.sum_mul]
        refine congrArg (· - r) (sum_congr rfl ?_)
        intro j hj
        rw [← Finset.mul_sum, hcol j hj]
      _ = _ := by
        rw [hrow i hi, sum_const, nsmul_eq_mul, hc, hp.1, V]
        ring
  intro l hl hil
  have hone := (sum_eq_sum_iff_of_le hle).mp htotal l (mem_erase.mpr ⟨hil.symm, hl⟩)
  rw [hcount] at hone
  have hcard : (common l).card = 1 := by exact_mod_cast hone
  simpa only [common, mem_filter] using card_eq_one_iff_existsUnique.mp hcard

/-- Recover both halves of the incidence structure from its column description. -/
theorem PlaneBlock.incidence (hp : PlaneBlock C r S) (hb : Binary C) (hr : 3 ≤ r) :
    ∃ I, IncidenceDesign C r I S := by
  let I := univ.filter (fun i => ∃ j ∈ S, C i j = 1)
  have hI {i j : Fin n} (hj : j ∈ S) (hij : C i j = 1) : i ∈ I :=
    mem_filter.mpr ⟨mem_univ i, j, hj, hij⟩
  have hri : ∀ i ∈ I, ∀ k ∉ S, C i k = 0 := by
    intro i hi k hk
    obtain ⟨j, hj, hij⟩ := (mem_filter.mp hi).2
    exact (hb i k).resolve_right (fun hik => hk ((hp.2.2 j hj k).mp ⟨i, hij, hik⟩))
  have hci : ∀ j ∈ S, ∀ i ∉ I, C i j = 0 :=
    fun j hj i hi => (hb i j).resolve_right (fun hij => hi (hI hj hij))
  have hrd : ∀ i ∈ I, row C i = r := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := (mem_filter.mp hi).2
    exact (hp.2.1 j hj).2.1 i hij
  have hcd : ∀ j ∈ S, col C j = r := fun j hj => (hp.2.1 j hj).1
  have hrow : ∀ i ∈ I, ∑ j ∈ S, C i j = r := by
    intro i hi
    exact (sum_subset (subset_univ S) (fun j _ hj => hri i hi j hj)).trans (hrd i hi)
  have hcol : ∀ j ∈ S, ∑ i ∈ I, C i j = r := by
    intro j hj
    exact (sum_subset (subset_univ I) (fun i _ hi => hci j hj i hi)).trans (hcd j hj)
  have hc : I.card = S.card := by
    have heq : (I.card : ℝ) * r = (S.card : ℝ) * r := by
      calc
        _ = ∑ _ ∈ I, r := by simp
        _ = ∑ i ∈ I, ∑ j ∈ S, C i j := (sum_congr rfl hrow).symm
        _ = ∑ j ∈ S, ∑ i ∈ I, C i j := sum_comm
        _ = ∑ _ ∈ S, r := sum_congr rfl hcol
        _ = _ := by simp
    have hr' : r ≠ 0 := by linarith
    exact_mod_cast mul_right_cancel₀ hr' heq
  refine ⟨I, hc, ?_, hri, hci, hrd, hcd, ?_, dual_intersection hb hp hc hrow hcol⟩
  · rw [hp.1, V]
    ring
  · intro j hj k hk hjk
    obtain ⟨i, hij, hik⟩ := (hp.2.2 j hj k).mpr hk
    refine ⟨i, ⟨hI hj hij, hij, hik⟩, ?_⟩
    rintro l ⟨_, hlj, hlk⟩
    exact (hp.2.1 j hj).2.2 k hjk l i hlj hlk hij hik

/-- An isolated incidence design satisfies the column criterion. -/
theorem IncidenceDesign.planeBlock (h : IncidenceDesign C r I S) (hb : Binary C)
    (hr : 3 ≤ r) : PlaneBlock C r S := by
  have hI {i j : Fin n} (hj : j ∈ S) (hij : C i j = 1) : i ∈ I := by
    by_contra hi
    exact zero_ne_one ((h.col_isolated j hj i hi).symm.trans hij)
  have hS {i j : Fin n} (hi : i ∈ I) (hij : C i j = 1) : j ∈ S := by
    by_contra hj
    exact zero_ne_one ((h.row_isolated i hi j hj).symm.trans hij)
  have hg : ∀ j ∈ S, Good C r j := by
    intro j hj
    refine ⟨h.col_degree j hj, fun i hij => h.row_degree i (hI hj hij), ?_⟩
    intro k hjk i l hij hik hlj hlk
    exact (h.col_pair j hj k (hS (hI hj hij) hik) hjk).unique
      ⟨hI hj hij, hij, hik⟩ ⟨hI hj hlj, hlj, hlk⟩
  refine ⟨?_, hg, ?_⟩
  · rw [h.size, V]
    ring
  · intro j hj k
    constructor
    · rintro ⟨i, hij, hik⟩
      exact hS (hI hj hij) hik
    · intro hk
      by_cases hjk : j = k
      · subst k
        exact good_touch_self hb hr (hg j hj)
      · obtain ⟨i, ⟨_, hij, hik⟩, _⟩ := h.col_pair j hj k hk hjk
        exact ⟨i, hij, hik⟩

theorem planeBlock_iff_incidence (hb : Binary C) (hr : 3 ≤ r) (S : Finset (Fin n)) :
    PlaneBlock C r S ↔ ∃ I, IncidenceDesign C r I S :=
  ⟨fun hp => hp.incidence hb hr, fun ⟨_, h⟩ => h.planeBlock hb hr⟩

/-- A row belongs to the block exactly when it hits at least one of its columns. -/
theorem IncidenceDesign.mem_rows (h : IncidenceDesign C r I S) (hb : Binary C)
    (hr : 3 ≤ r) (i : Fin n) : i ∈ I ↔ ∃ j ∈ S, C i j = 1 := by
  constructor
  · intro hi
    by_contra hmiss
    have hz : row C i = 0 := by
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ S
      · exact (hb i j).resolve_right fun hij => hmiss ⟨j, hj, hij⟩
      · exact h.row_isolated i hi j hj
    linarith [h.row_degree i hi]
  · rintro ⟨j, hj, hij⟩
    by_contra hi
    exact zero_ne_one ((h.col_isolated j hj i hi).symm.trans hij)

theorem planeBlock_iff_unique_incidence (hb : Binary C) (hr : 3 ≤ r) (S : Finset (Fin n)) :
    PlaneBlock C r S ↔ ∃! I, IncidenceDesign C r I S := by
  constructor
  · intro hp
    obtain ⟨I, hI⟩ := hp.incidence hb hr
    refine ⟨I, hI, ?_⟩
    intro J hJ
    ext i
    exact (hJ.mem_rows hb hr i).trans (hI.mem_rows hb hr i).symm
  · exact fun ⟨_, h, _⟩ => h.planeBlock hb hr

theorem onPlane_iff_incidence (hb : Binary C) (hr : 3 ≤ r) (j : Fin n) :
    OnPlane C r j ↔ ∃ I S, j ∈ S ∧ IncidenceDesign C r I S := by
  constructor
  · rintro ⟨S, hj, hp⟩
    obtain ⟨I, hI⟩ := hp.incidence hb hr
    exact ⟨I, S, hj, hI⟩
  · exact fun ⟨_, S, hj, h⟩ => ⟨S, hj, h.planeBlock hb hr⟩

end SparseDet
