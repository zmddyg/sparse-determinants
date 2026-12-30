module

public import SparseDet.Loss
public import SparseDet.DenDefs
public import SparseDet.LocalPlane

@[expose] public section

/-! A single projective plane block has a common inverse denominator, even if
    the other components have no design structure. -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace SparseDet

variable {n q : ℕ} {C : Mat n} {r : ℝ} {S : Finset (Fin n)}

/-- Read a single row of `(Cᵀ C) C⁻¹ = Cᵀ` using the block's centered columns. -/
private theorem plane_inverse_row (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (hS : PlaneBlock C r S) (j : Fin n) (hj : j ∈ S) (i : Fin n) :
    (r - 1) * C⁻¹ j i + (∑ k ∈ S, C⁻¹ k i) = C i j := by
  have hg := hS.2.1 j hj
  have he (k : Fin n) : (Cᵀ * C) j k =
      (if k = j then r - 1 else 0) + (if k ∈ S then 1 else 0) := by
    rw [Matrix.mul_apply]
    simp only [transpose_apply]
    rw [← good_gram_eq hb hr hg k, gram_symm, add_comm, ← sub_eq_iff_eq_add]
    simpa only [centered, hS.2.2 j hj k] using good_centered_of_good hb hr hg k
  have hinv : (Cᵀ * C * C⁻¹) j i = C i j := by
    rw [Matrix.mul_nonsing_inv_cancel_right C Cᵀ (isUnit_iff_ne_zero.mpr hn), transpose_apply]
  rw [← hinv, Matrix.mul_apply]
  simp [he, add_mul, ite_mul, sum_add_distrib, sum_ite_mem]

/-- An incident row lies entirely in the block and has degree `r`. -/
private theorem plane_incident_sum (hb : Binary C) (hS : PlaneBlock C r S) (i : Fin n) :
    ∑ j ∈ S, C i j = r * (if ∃ j ∈ S, C i j = 1 then 1 else 0) := by
  split
  · next hi =>
      obtain ⟨j, hj, hij⟩ := hi
      rw [mul_one, ← (hS.2.1 j hj).2.1 i hij, row]
      refine sum_subset (subset_univ S) fun k _ hk => ?_
      exact (hb i k).resolve_right fun hik => hk ((hS.2.2 j hj k).mp ⟨i, hij, hik⟩)
  · next hi =>
      rw [mul_zero]
      exact sum_eq_zero fun j hj => (hb i j).resolve_right fun hij => hi ⟨j, hj, hij⟩

/-- Summing the inverse equations over one block gives the row incidence indicator. -/
private theorem plane_inverse_sum (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (hS : PlaneBlock C r S) (i : Fin n) :
    r * (∑ k ∈ S, C⁻¹ k i) = if ∃ j ∈ S, C i j = 1 then 1 else 0 := by
  apply mul_left_cancel₀ (show r ≠ 0 by linarith)
  rw [← plane_incident_sum hb hS i]
  calc
    _ = ∑ j ∈ S, ((r - 1) * C⁻¹ j i + ∑ k ∈ S, C⁻¹ k i) := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, hS.1, V]
      ring
    _ = _ := sum_congr rfl fun j hj => plane_inverse_row hb hn hr hS j hj i

theorem plane_entry (hb : Binary C) (hn : C.det ≠ 0) (hq : 3 ≤ q)
    (j : Fin n) (hj : OnPlane C (q : ℝ) j) (i : Fin n) :
    ∃ z : ℤ, ((q * (q - 1) : ℕ) : ℝ) * C⁻¹ j i = (z : ℝ) := by
  obtain ⟨S, hjS, hS⟩ := hj
  have hr : 3 ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨a, ha⟩ : ∃ a : ℤ, C i j = (a : ℝ) := by
    rcases hb i j with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  refine ⟨(q : ℤ) * a - (if ∃ k ∈ S, C i k = 1 then 1 else 0), ?_⟩
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast, ← ha, Int.cast_ite, Int.cast_one, Int.cast_zero,
    ← plane_inverse_sum hb hn hr hS i, ← plane_inverse_row hb hn hr hS j hjS i]
  ring

end SparseDet
