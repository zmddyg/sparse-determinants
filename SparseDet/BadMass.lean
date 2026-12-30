module

public import SparseDet.Loss

@[expose] public section

/-! Bounding the total degree of bad columns by the first three losses. -/

noncomputable section
open Finset
open scoped Classical
namespace SparseDet

variable {n : ℕ} {C : Mat n} {r : ℝ}

theorem rowErr_nonneg (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    0 ≤ rowErr C r := by
  have hr0 : 0 < r := by linarith
  exact sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (div_pos (row_pos hb hn i) hr0).le

theorem colErr_nonneg (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    0 ≤ colErr C r :=
  sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (supporting_denom_pos hr (col_one_le hb hn j)).le

private theorem rep_term_nonneg (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) (j : Fin n) :
    0 ≤ f (r-1) (r * col C j) * E C r j := by
  have h : r ≤ r * col C j :=
    le_mul_of_one_le_right (by linarith) (col_one_le hb hn j)
  exact mul_nonneg (f_pos (by linarith) (by linarith)).le (E_nonneg hb hr j)

theorem repErr_nonneg (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r) :
    0 ≤ repErr C r :=
  sum_nonneg fun j _ => rep_term_nonneg hb hn hr j

/- Integrality is needed only here. If a degree is irregular it differs
from r by at least one, so its relative deviation cannot be too small. -/
private theorem irregular_square {d : ℝ} (hr : 3 ≤ r) (hint : ∃ q : ℕ, r = q)
    (hd : 1 ≤ d) (hdint : ∃ m : ℕ, d = m) (hne : d ≠ r) :
    d^2 ≤ (r+1)^2 * (d-r)^2 := by
  have hgap : 1 ≤ |d-r| := by
    obtain ⟨q, rfl⟩ := hint
    obtain ⟨m, rfl⟩ := hdint
    have hmq : m ≠ q := fun he => hne (by rw [he])
    rcases lt_or_gt_of_ne hmq with h | h
    · have h' : (m:ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith only [h']) (neg_le_abs _)
    · have h' : (q:ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith only [h']) (le_abs_self _)
  have hr0 : 0 ≤ r := by linarith
  have hlin : d ≤ (r+1) * |d-r| := by
    linarith only [le_abs_self (d-r), mul_le_mul_of_nonneg_left hgap hr0]
  have hs := pow_le_pow_left₀ (zero_le_one.trans hd) hlin 2
  rwa [mul_pow, sq_abs] at hs

private theorem irregular_col {d : ℝ} (hr : 3 ≤ r) (hint : ∃ q : ℕ, r = q)
    (hd : 1 ≤ d) (hdint : ∃ m : ℕ, d = m) (hne : d ≠ r) :
    d ≤ (r+1)^2 * ((d-r)^2 / (1 + lam r * (d-r)/r)) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hl, hu⟩ := lam_bounds hr
  have hden : 1 + lam r * (d-r)/r ≤ d := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hr0]
    calc
      _ ≤ lam r * (d-1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ r * (d-1) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hd)
      _ = _ := mul_comm _ _
  rw [← mul_div_assoc, le_div_iff₀ (supporting_denom_pos hr hd)]
  refine le_trans ?_ (irregular_square hr hint hd hdint hne)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left hden (zero_le_one.trans hd)

/- One incident irregular row suffices to charge this regular column to U. -/
private theorem irregular_hit (hb : Binary C) (hn : C.det ≠ 0) (hr : 3 ≤ r)
    (hint : ∃ q : ℕ, r = q) {i j : Fin n} (hij : C i j = 1) (hne : row C i ≠ r) :
    r ≤ r * (r+1)^2 * U C r j := by
  have hr0 : 0 < r := by linarith
  have hd := row_pos hb hn i
  have hterm : (r / row C i - 1)^2 ≤ U C r j := by
    have h : C i j * (r / row C i - 1)^2 ≤ U C r j :=
      single_le_sum (fun k _ => mul_nonneg (hb.entry_nonneg k j)
        (sq_nonneg (r / row C k - 1))) (mem_univ i)
    simpa only [hij, one_mul] using h
  have hl : 1 ≤ (r+1)^2 * (r / row C i - 1)^2 := by
    rw [show r / row C i - 1 = -(row C i - r) / row C i by field_simp; ring,
      div_pow, neg_sq, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact irregular_square hr hint (row_one_le hb hn i) (row_nat hb i) hne
  rw [mul_assoc]
  exact le_mul_of_one_le_right hr0.le
    (hl.trans (mul_le_mul_of_nonneg_left hterm (sq_nonneg _)))

private theorem bad_column_bound (hb : Binary C) (hn : C.det ≠ 0)
    (hr : 3 ≤ r) (hint : ∃ q : ℕ, r = q) (j : Fin n) :
    (if Good C r j then (0:ℝ) else col C j) ≤
      r * (r+1)^2 * U C r j +
      (r+1)^2 * ((col C j-r)^2 / (1 + lam r * (col C j-r)/r)) +
      r / coeff r * (f (r-1) (r * col C j) * E C r j) := by
  have hr0 : 0 < r := by linarith
  have hc := coeff_pos hr
  have h₁ := mul_nonneg (show 0 ≤ r * (r+1)^2 by positivity) (U_nonneg C hb r j)
  have h₂ := mul_nonneg (sq_nonneg (r+1))
    (div_nonneg (sq_nonneg (col C j-r)) (supporting_denom_pos hr (col_one_le hb hn j)).le)
  have h₃ := mul_nonneg (div_pos hr0 hc).le (rep_term_nonneg hb hn hr j)
  split_ifs with hg
  · exact add_nonneg (add_nonneg h₁ h₂) h₃
  by_cases hd : col C j = r
  · by_cases hs : ∀ i, C i j = 1 → row C i = r
    · have he : 2 ≤ E C r j := by
        by_contra! hlt
        apply hg
        refine ⟨hd, hs, ?_⟩
        intro k hjk i l hij hik hlj hlk
        by_contra hil
        exact hlt.not_ge (two_le_E hb hr hjk hil hij hik hlj hlk (hs i hij) (hs l hlj))
      refine le_add_of_nonneg_of_le (add_nonneg h₁ h₂) ?_
      rw [hd, ← pow_two, ← coeff, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
      exact le_mul_of_one_le_right hr0.le (by linarith)
    · push Not at hs
      obtain ⟨i, hij, hne⟩ := hs
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ h₂) h₃
      rw [hd]
      exact irregular_hit hb hn hr hint hij hne
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le h₁
      (irregular_col hr hint (col_one_le hb hn j) (col_nat hb j) hd)) h₃

/-- A constant independent of the matrix size controls the total degree of
columns that fail one or more of the three conditions defining goodness. -/
theorem bad_mass_bound (r : ℝ) (hr : 3 ≤ r) (hint : ∃ q : ℕ, r = q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (C : Mat n), Binary C → C.det ≠ 0 →
      (∑ j, if Good C r j then (0:ℝ) else col C j) ≤
        K * (rowSlack r * rowErr C r + coeff r * omegaC r * colErr C r + repErr C r) := by
  let A := r * (r+1)^2 * r
  let B := (r+1)^2
  let D := r / coeff r
  let K := max (max (A / rowSlack r) (B / (coeff r * omegaC r))) D
  have hA : A ≤ K * rowSlack r :=
    (div_le_iff₀ (rowSlack_pos hr)).mp (le_max_of_le_left (le_max_left _ _))
  have hB : B ≤ K * (coeff r * omegaC r) :=
    (div_le_iff₀ (mul_pos (coeff_pos hr) (omegaC_pos hr))).mp
      (le_max_of_le_left (le_max_right _ _))
  have hD : D ≤ K := le_max_right _ _
  have hK : 0 < K := (div_pos (by linarith : 0 < r) (coeff_pos hr)).trans_le hD
  refine ⟨K, hK, ?_⟩
  intro n C hb hn
  calc
    _ ≤ A * rowErr C r + B * colErr C r + D * repErr C r := by
      have h := sum_le_sum (s := univ) fun j _ => bad_column_bound hb hn hr hint j
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_U hb hn hr, ← mul_assoc] at h
      exact h
    _ ≤ _ := by
      rw [mul_add K, mul_add K, ← mul_assoc K, ← mul_assoc K (coeff r * omegaC r)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hA (rowErr_nonneg hb hn hr))
        (mul_le_mul_of_nonneg_right hB (colErr_nonneg hb hn hr)))
        (mul_le_mul_of_nonneg_right hD (repErr_nonneg hb hn hr))

end SparseDet
