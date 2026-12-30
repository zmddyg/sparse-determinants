module

public import SparseDet.Bound
public import SparseDet.Parameters
public import SparseDet.Incidence
public import SparseDet.PlaneEquality

@[expose] public section

/-!
# The principal statements with the notation of the manuscript

A binary matrix has **real** entries individually equal to 0 or 1. No individual
row or column degrees are prescribed. The conclusions also cover the empty
matrix. For an explicit incidence description of equality, see
`equality_iff_designs` and `IncidenceDesign`.
-/

noncomputable section
open Real Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

/-- The affine bound at every real density, for any number of ones. -/
theorem all_densities (hb : Binary C) (hr : 3 ≤ r) :
    0 < deriv ell r ∧
      |C.det| ≤ exp ((n:ℝ) * ell r + deriv ell r * (weight C - r * ↑n)) := by
  rw [ell_deriv hr]
  exact ⟨slope_pos hr, tangent_bound hb hr⟩

/-- The power form of the paper, with v = r²-r+1 expanded. -/
theorem total_budget (hb : Binary C) (hr : 3 ≤ r) (hw : weight C ≤ r * ↑n) :
    |C.det| ≤ (r * (r-1) ^ (((r^2-r+1) - 1) / 2)) ^ ((n:ℝ)/(r^2-r+1)) := by
  have hv : V r = r^2-r+1 := by unfold V; ring
  rw [← hv, ← budget_rpow n hr]
  exact budget_bound hb hr hw

/-- The same statement, taking the mean degree directly. -/
theorem mean_density (hb : Binary C) (hr : 3 ≤ weight C / ↑n) :
    |C.det| ≤ exp ((n:ℝ) * ell (weight C / ↑n)) := by
  have hn : (n:ℝ) ≠ 0 := by
    intro h
    rw [h, div_zero] at hr
    norm_num at hr
  exact budget_bound hb hr (le_of_eq (div_mul_cancel₀ _ hn).symm)

/-- Stability at integer density, with a strictly positive constant chosen
before both the order and the matrix. The inequality is also true when singular. -/
theorem stability (q : ℕ) (hq : 3 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} (C : Mat n), Binary C →
      |C.det| ≤ exp ((n:ℝ) * ell q + deriv ell q * (weight C - (q:ℝ) * ↑n) -
        ε * (outside C q : ℝ)) := by
  have hr : (3:ℝ) ≤ q := by exact_mod_cast hq
  simp only [ell_deriv hr]
  exact stable_tangent q hr ⟨q, rfl⟩

private theorem integral_of_zero_loss (hb : Binary C) (hn : C.det ≠ 0)
    (hr : 3 ≤ r) (hl : loss C r = 0) (i : Fin n) : ∃ q : ℕ, r = q := by
  have hp := rowSlack_pos hr
  have hr0 : 0 < r := by linarith
  have ha : 0 < r-1 := by linarith
  have h₂ := mul_nonneg (mul_pos (coeff_pos hr) (omegaC_pos hr)).le
    (colErr_nonneg hb hn hr)
  have h₃ := repErr_nonneg hb hn hr
  have hf : 0 ≤ flow C r := sum_nonneg (fun j _ => flowAt_nonneg hb hr j)
  have h₄ := div_nonneg hf (show (0:ℝ) ≤ 6 * (r-1) * (r^2)^2 by positivity)
  have hz : rowErr C r = 0 := by
    have h₁ := rowErr_nonneg hb hn hr
    unfold loss at hl
    exact le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith only [h₂,h₃,h₄,hl] : rowSlack r * rowErr C r ≤ 0) hp) h₁
  have hpos (k : Fin n) : 0 < row C k / r := div_pos (row_pos hb hn k) hr0
  have hh := (sum_eq_zero_iff_of_nonneg
    (s := univ) (f := fun k => (row C k / r - 1)^2 / (row C k / r))
    (fun k _ => div_nonneg (sq_nonneg _) (hpos k).le)).mp hz i (mem_univ i)
  have heq := (div_eq_zero_iff.mp hh).resolve_right (hpos i).ne'
  have hd : row C i = r := (div_eq_one_iff_eq hr0.ne').mp
    (sub_eq_zero.mp (sq_eq_zero_iff.mp heq))
  obtain ⟨q, hq⟩ := row_nat hb i
  exact ⟨q, hd.symm.trans hq⟩

theorem equality_iff (hb : Binary C) (hr : 3 ≤ r) :
    |C.det| = exp ((n:ℝ) * ell r + deriv ell r * (weight C - r * ↑n)) ↔
      ∀ j, OnPlane C r j := by
  rw [ell_deriv hr]
  constructor
  · intro he j
    have hn : C.det ≠ 0 := abs_pos.mp (he.symm ▸ exp_pos _)
    have hl := congrArg Real.log he
    rw [Real.log_exp] at hl
    have hz : loss C r = 0 := by
      linarith only [loss_bound hb hn hr, loss_nonneg hb hn hr, hl]
    obtain ⟨_,_,h⟩ := outside_loss r hr (integral_of_zero_loss hb hn hr hz j)
    have ho := h C hb hn
    rw [hz, mul_zero] at ho
    have hz' : outside C r = 0 := by exact_mod_cast (le_antisymm ho (Nat.cast_nonneg _))
    by_contra hbad
    have hj : j ∈ univ.filter (fun k => ¬OnPlane C r k) := mem_filter.mpr ⟨mem_univ _,hbad⟩
    exact (card_pos.mpr ⟨j,hj⟩).ne' hz'
  · intro hp
    have hn := plane_nonsingular hb hr hp
    rw [plane_weight hb hr hp, sub_self, mul_zero, add_zero,
      ← plane_log_eq hb hn hr hp, exp_log (abs_pos.mpr hn)]

/-- A concrete incidence-geometry version, without `Good` or spectral
conditions in the statement. Each row and column set is isolated,
and the two pairwise-unique intersection axioms are explicit. -/
theorem equality_iff_designs (hb : Binary C) (hr : 3 ≤ r) :
    |C.det| = exp ((n:ℝ) * ell r + deriv ell r * (weight C - r * ↑n)) ↔
      ∀ j, ∃ I S : Finset (Fin n), j ∈ S ∧ IncidenceDesign C r I S := by
  rw [equality_iff hb hr]
  constructor
  · intro h j
    obtain ⟨S,hj,hS⟩ := h j
    obtain ⟨I,hI⟩ := hS.incidence hb hr
    exact ⟨I,S,hj,hI⟩
  · intro h j
    obtain ⟨I,S,hj,hI⟩ := h j
    exact ⟨S,hj,hI.planeBlock hb hr⟩

theorem budget_equality_iff (hb : Binary C) (hr : 3 ≤ r) (hw : weight C ≤ r * ↑n) :
    |C.det| = exp ((n:ℝ)*ell r) ↔ ∀ j, OnPlane C r j := by
  constructor
  · intro h
    refine (equality_iff hb hr).mp (le_antisymm (all_densities hb hr).2 ?_)
    rw [h, Real.exp_le_exp]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (all_densities hb hr).1.le (sub_nonpos.mpr hw))
  · intro hp
    have h := (equality_iff hb hr).mpr hp
    rwa [plane_weight hb hr hp, sub_self, mul_zero, add_zero] at h

end SparseDet
