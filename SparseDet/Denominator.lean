module

public import SparseDet.Paper
public import SparseDet.Cramer
public import SparseDet.PlaneClear
public import SparseDet.Complement
public import SparseDet.PlaneRate

@[expose] public section

/-!
# The least common denominator of the inverse

Remove one entire plane component at a time. Both its common clearing integer
and the determinant estimate on the plane-free remainder have a strictly
smaller rate than the determinant bound. The choice of gap is uniform in n.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace SparseDet

private theorem inverse_clearing {q : ℕ} (hq : 3 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (C : Mat n), Binary C → C.det ≠ 0 →
      weight C ≤ (q:ℝ) * ↑n →
      ∃ d : ℕ, 0 < d ∧ Clears C⁻¹ d ∧ (d:ℝ) ≤ exp ((ell q - δ) * ↑n) := by
  have hr : (3:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨ε,hε,hs⟩ := stable_tangent (q:ℝ) hr ⟨q,rfl⟩
  obtain ⟨η,hη,hp⟩ := plane_rate hq
  let δ := min ε η
  have hV : 0 < V q := by unfold V; nlinarith [sq_nonneg ((q:ℝ)-1)]
  have hδ : 0 < δ := lt_min hε hη
  have hd : ((q * (q-1) : ℕ) : ℝ) ≤ exp ((ell q - δ) * V q) :=
    hp.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right ε η) _) hV.le))
  refine ⟨δ,hδ,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hb hn hw
    by_cases h : ∃ j, OnPlane C q j
    · obtain ⟨j, S, hj, hS⟩ := h
      obtain ⟨I,hIS⟩ := hS.incidence hb hr
      obtain ⟨m,B,hm,hmn,hbB,hnB,hwB,hc⟩ := plane_complement hb hn hr hw hIS
      obtain ⟨d,hd0,hclear,hdB⟩ := ih m hm B hbB hnB hwB
      refine ⟨q * (q-1) * d, Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd0, ?_, ?_⟩
      · intro k i
        by_cases hk : k ∈ S
        · obtain ⟨z,hz⟩ := plane_entry hb hn hq k ⟨S,hk,hS⟩ i
          refine ⟨(d:ℤ)*z, ?_⟩
          rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hz]
          ring
        · obtain ⟨z,hz⟩ := hc d hclear k hk i
          refine ⟨((q * (q-1) : ℕ):ℤ)*z, ?_⟩
          rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hz, mul_assoc]
      · rw [Nat.cast_mul]
        refine (mul_le_mul hd hdB (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
        rw [← Real.exp_add, ← hmn, mul_add, add_comm]
    · have hO : outside C q = n := by
        push Not at h
        simp [outside, h]
      obtain ⟨d,hd0,hc,he⟩ := det_clears hb hn
      refine ⟨d,hd0,hc,he.le.trans ((hs C hb).trans (Real.exp_le_exp.mpr ?_))⟩
      rw [hO]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (slope_pos hr).le (sub_nonpos.mpr hw)
      have h2 := mul_le_mul_of_nonneg_right (show δ ≤ ε from min_le_left _ _) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      linarith only [h1,h2]

/-- Corollary of the manuscript. The denominator is the least positive
integer clearing *all* entries, not a denominator of an individual weight. -/
theorem inverse_denominator (q : ℕ) (hq : 3 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (C : Mat n), Binary C → C.det ≠ 0 →
      weight C ≤ (q:ℝ) * ↑n →
      ∃ d : ℕ, IsLeastDen C⁻¹ d ∧ (d:ℝ) ≤ exp ((ell q - δ) * ↑n) := by
  obtain ⟨δ,hδ,h⟩ := inverse_clearing hq
  refine ⟨δ,hδ,?_⟩
  intro n C hb hn hw
  obtain ⟨d,hd,hc,he⟩ := h C hb hn hw
  obtain ⟨e,hleast,hle⟩ := leastDen_exists hd hc
  exact ⟨e,hleast,(Nat.cast_le.mpr hle).trans he⟩

end SparseDet
