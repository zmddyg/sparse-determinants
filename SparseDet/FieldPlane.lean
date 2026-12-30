module

public import SparseDet.Definitions

@[expose] public section

/-! Symmetric coordinates for the projective plane over a finite field. -/

noncomputable section
open scoped Classical
open Sum
namespace SparseDet

/-- The affine chart, its finite directions, and the vertical direction. -/
abbrev PlaneIndex (K : Type) := (K × K) ⊕ Option K

variable {K : Type} [Field K]

/-- Points and lines have the same index type. The line at infinity has index
    `inr none`, while `inr (some x)` indexes the vertical line at `x`. -/
def Incident : PlaneIndex K → PlaneIndex K → Prop
  | inl (a, b), inl (x, y) => b + y = a * x
  | inl (a, _), inr (some x) => a = x
  | inr (some x), inl (a, _) => a = x
  | inl _, inr none => False
  | inr none, inl _ => False
  | inr i, inr j => i = none ∨ j = none

theorem incident_symm (i j : PlaneIndex K) : Incident i j ↔ Incident j i := by
  rcases i with ⟨a,b⟩ | (_ | a) <;> rcases j with ⟨x,y⟩ | (_ | x) <;>
    simp [Incident, add_comm, mul_comm]

theorem incident_count [Fintype K] (i : PlaneIndex K) :
    (∑ j, if Incident i j then (1 : ℝ) else 0) = (Fintype.card K : ℝ) + 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option]
  rcases i with ⟨a,b⟩ | (_ | a)
  · simp [Incident, ← eq_sub_iff_add_eq']
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · simp [Incident, add_comm]
  · simp [Incident]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [hx]
    · simp

private theorem affine_pair {a b x y : K}
    (hne : (inl (a,b) : PlaneIndex K) ≠ inl (x,y)) :
    ∃! k : PlaneIndex K, Incident k (inl (a,b)) ∧ Incident k (inl (x,y)) := by
  by_cases hax : a = x
  · subst x
    refine ⟨inr (some a), ⟨rfl,rfl⟩, ?_⟩
    rintro (⟨u,v⟩ | (_ | u)) ⟨h,h'⟩
    · change v + b = u * a at h
      change v + y = u * a at h'
      have hby := add_left_cancel (h.trans h'.symm)
      exact (hne (by rw [hby])).elim
    · exact False.elim h
    · change a = u at h
      rw [h]
  · let c := (b-y) / (a-x)
    have hc : c * (a-x) = b-y := div_mul_cancel₀ _ (sub_ne_zero.mpr hax)
    refine ⟨inl (c,c*a-b), ⟨sub_add_cancel _ _, ?_⟩, ?_⟩
    · change c*a-b+y = c*x
      linear_combination hc
    rintro (⟨u,v⟩ | (_ | u)) ⟨h,h'⟩
    · change v + b = u * a at h
      change v + y = u * x at h'
      have hu : u = c := (eq_div_iff (sub_ne_zero.mpr hax)).mpr (by linear_combination h' - h)
      have hv : v = u*a-b := eq_sub_iff_add_eq.mpr h
      rw [hv,hu]
    · exact False.elim h
    · change a = u at h
      change x = u at h'
      exact (hax (h.trans h'.symm)).elim

private theorem mixed_pair (a b : K) (i : Option K) :
    ∃! k : PlaneIndex K, Incident k (inl (a,b)) ∧ Incident k (inr i) := by
  cases i with
  | none =>
    refine ⟨inr (some a), ⟨rfl, Or.inr rfl⟩, ?_⟩
    rintro (⟨u,v⟩ | (_ | u)) ⟨h,h'⟩
    · exact False.elim h'
    · exact False.elim h
    · change a = u at h
      rw [h]
  | some t =>
    refine ⟨inl (t,t*a-b), ⟨sub_add_cancel _ _, rfl⟩, ?_⟩
    rintro (⟨u,v⟩ | (_ | u)) ⟨h,h'⟩
    · change v+b = u*a at h
      change u = t at h'
      rw [eq_sub_iff_add_eq.mpr h,h']
    · exact False.elim h
    · simp [Incident] at h'

/-- Every two distinct points determine exactly one line. -/
theorem incident_unique {i j : PlaneIndex K} (hne : i ≠ j) :
    ∃! k, Incident k i ∧ Incident k j := by
  rcases i with ⟨a,b⟩ | i <;> rcases j with ⟨x,y⟩ | j
  · exact affine_pair hne
  · exact mixed_pair a b j
  · simpa only [and_comm] using mixed_pair x y i
  · refine ⟨inr none, ⟨Or.inl rfl, Or.inl rfl⟩, ?_⟩
    rintro (⟨a,b⟩ | (_ | t)) ⟨h,h'⟩
    · cases i <;> cases j <;> simp_all [Incident]
    · rfl
    · simp [Incident] at h h'
      exact (hne (by rw [h,h'])).elim

end SparseDet
