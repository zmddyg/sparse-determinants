module

public import SparseDet.Definitions
public import SparseDet.ScalarPath

@[expose] public section

/-!
# The supporting plane

The scalar integral in the proof can be handled using its elementary primitive.
For an increment `d > 0`, the derivative of `F a d t` is `t / (a + d*t)`.
The derivative of `S a d t` is its square. The mean value theorem then proves
the two bounds on the mean and the quadratic inequality underlying Jensen's step.
-/

noncomputable section
namespace SparseDet

namespace Support

private def F (a d t : ℝ) : ℝ := a * (remLog a (a + d * t) / d ^ 2)
private def G (a d t : ℝ) : ℝ := t ^ 2 / (a + d * t)
private def S (a d t : ℝ) : ℝ := (2 * F a d t - G a d t) / d

private lemma F_zero {a : ℝ} (ha : 0 < a) (d : ℝ) : F a d 0 = 0 := by
  simp [F, remLog, ha.ne']

private lemma F_one (a z : ℝ) : F a (z - a) 1 = a * f a z := by
  simp [F, f]

private lemma G_zero (a d : ℝ) : G a d 0 = 0 := by
  simp [G]

private lemma derivF {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 ≤ t) :
    HasDerivAt (F a d) (t / (a + d * t)) t := by
  have hz : 0 < a + d * t := by positivity
  have hs : 0 < shift a t (a + d) := by simpa [shift, mul_comm t d] using hz
  have h := hasDeriv_shift_rem ha hs
  simp only [shift, add_sub_cancel_left, mul_comm _ d] at h
  refine ((h.div_const (d ^ 2)).const_mul a).congr_deriv ?_
  field_simp

private lemma derivG {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 ≤ t) :
    HasDerivAt (G a d) (t * (2 * a + d * t) / (a + d * t) ^ 2) t := by
  have hz : 0 < a + d * t := by positivity
  have hp : HasDerivAt (fun s => a + d * s) d t :=
    (hasDerivAt_const_mul d).const_add a
  refine (((hasDerivAt_id' t).fun_pow 2).fun_div hp hz.ne').congr_deriv ?_
  norm_num
  ring

private lemma derivS {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 ≤ t) :
    HasDerivAt (S a d) (t ^ 2 / (a + d * t) ^ 2) t := by
  have hz : 0 < a + d * t := by positivity
  refine ((((derivF ha hd ht).const_mul 2).fun_sub (derivG ha hd ht)).div_const d).congr_deriv ?_
  field_simp
  ring

private lemma at_one (g w : ℝ → ℝ) (hzero : g 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt g (w t) t) :
    ∃ t : ℝ, 0 < t ∧ g 1 = w t := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g w zero_lt_one
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.1.le)
  exact ⟨t, ht.1, by simpa [hzero] using he.symm⟩

private lemma lower {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    3 < 2 * (3 * a + 2 * d) * F a d 1 := by
  obtain ⟨t, ht, he⟩ := at_one
    (fun t => F a d t - 3 / 2 * G (3 * a) (2 * d) t)
    (fun t => d ^ 2 * t ^ 3 / ((a + d * t) * (3 * a + 2 * d * t) ^ 2))
    (by simp [F_zero ha, G_zero]) (by
      intro t ht
      have ha' : 0 < 3 * a := by positivity
      have hd' : 0 < 2 * d := by positivity
      refine ((derivF ha hd ht).fun_sub ((derivG ha' hd' ht).const_mul (3/2))).congr_deriv ?_
      field_simp
      ring)
  have h : 0 < F a d 1 - 3 / 2 * G (3 * a) (2 * d) 1 := he.symm ▸ (by positivity)
  simp only [G, one_pow, mul_one] at h
  field_simp at h
  linarith only [h]

private lemma upper {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (2 * a + d) * F a d 1 < 1 := by
  obtain ⟨t, ht, he⟩ := at_one
    (fun t => G (2 * a) d t - F a d t)
    (fun t => a * d * t ^ 2 / ((a + d * t) * (2 * a + d * t) ^ 2))
    (by simp [F_zero ha, G_zero]) (by
      intro t ht
      have ha' : 0 < 2 * a := by positivity
      refine ((derivG ha' hd ht).fun_sub (derivF ha hd ht)).congr_deriv ?_
      field_simp
      ring)
  have h : 0 < G (2 * a) d 1 - F a d 1 := he.symm ▸ (by positivity)
  simp only [G, one_pow, mul_one] at h
  field_simp at h
  linarith only [h]

/- The derivative of the difference in this quadratic inequality is a square
   times a nonnegative factor. We will choose q so the left side is q * F. -/
private lemma quadratic {a d e : ℝ} (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (q : ℝ) :
    (2 * q - 1) * F a d 1 - (e - d) * S a d 1 ≤ q ^ 2 * F a e 1 := by
  obtain ⟨t, ht, heq⟩ := at_one
    (fun t => q ^ 2 * F a e t - ((2 * q - 1) * F a d t - (e - d) * S a d t))
    (fun t => t * (q * (a + d * t) - (a + e * t)) ^ 2 /
      ((a + e * t) * (a + d * t) ^ 2))
    (by simp [S, F_zero ha, G_zero]) (by
      intro t ht
      refine (((derivF ha he ht).const_mul (q ^ 2)).fun_sub
        (((derivF ha hd ht).const_mul (2*q-1)).fun_sub
          ((derivS ha hd ht).const_mul (e-d)))).congr_deriv ?_
      field_simp
      ring)
  apply sub_nonneg.mp
  rw [heq]
  positivity

end Support

open Support

private lemma supportV_pos {r : ℝ} (hr : 3 ≤ r) : 0 < V r := by
  unfold V
  nlinarith [sq_nonneg (r - 1)]

theorem coeff_pos {r : ℝ} (hr : 3 ≤ r) : 0 < coeff r := by
  have ha : 0 < r - 1 := by linarith
  have hv := supportV_pos hr
  have h := lower ha hv
  have hp : 0 < F (r - 1) (V r) 1 :=
    pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 3) h) (by positivity)
  unfold V at hp
  rw [F_one] at hp
  exact pos_of_mul_pos_right hp ha.le

theorem lam_bounds {r : ℝ} (hr : 3 ≤ r) : 2/3 ≤ lam r ∧ lam r < 1 := by
  have ha : 0 < r - 1 := by linarith
  have hv := supportV_pos hr
  have hc := coeff_pos hr
  have hl := lower ha hv
  have hu := upper ha hv
  have hf : F (r - 1) (V r) 1 = (r - 1) * coeff r := F_one _ _
  rw [hf] at hl hu
  unfold lam
  rw [le_div_iff₀ (mul_pos hv hc), div_lt_iff₀ (mul_pos hv hc)]
  unfold V at hl hu ⊢
  constructor
  · apply (mul_le_mul_iff_of_pos_right ha).mp
    rw [sub_mul _ (1 / (r - 1)), div_mul_cancel₀ _ ha.ne']
    linarith only [hl]
  · apply (mul_lt_mul_iff_of_pos_right ha).mp
    rw [sub_mul _ (1 / (r - 1)), div_mul_cancel₀ _ ha.ne']
    linarith only [hu]

theorem omegaC_pos {r : ℝ} (hr : 3 ≤ r) : 0 < omegaC r := by
  have hr' : 0 < r := by linarith
  have hl := (lam_bounds hr).1
  have h : 0 < 2/3 * (V r / r^2 - 1/4) - 1/r := by
    unfold V
    field_simp
    nlinarith [sq_nonneg (r - 3)]
  have h' : 0 ≤ V r / r^2 - 1/4 := by linarith only [h, one_div_pos.mpr hr']
  unfold omegaC
  refine mul_pos (by linarith only [hl]) ?_
  linarith only [h, mul_le_mul_of_nonneg_right hl h']

theorem supporting_denom_pos {r b : ℝ} (hr : 3 ≤ r) (hb : 1 ≤ b) :
    0 < 1 + lam r * (b-r) / r := by
  have hr' : 0 < r := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨hl, hu⟩ := lam_bounds hr
  have hl' : 0 < lam r := by linarith
  rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hr'.ne', ← add_sub_assoc]
  exact sub_pos.mpr (hu.trans (lt_add_of_pos_right _ (by positivity)))

private lemma support_scale {r : ℝ} (hr : 3 ≤ r) (b : ℝ) :
    (r*b - (r-1) - V r) * S (r-1) (V r) 1 =
      ((1 + lam r * (b-r) / r) - 1) * F (r-1) (V r) 1 := by
  have hr' : 0 < r := by linarith
  have ha : 0 < r - 1 := by linarith
  have hc := coeff_pos hr
  have hv := supportV_pos hr
  have hf : F (r-1) (V r) 1 = (r-1) * coeff r := F_one _ _
  have hg : G (r-1) (V r) 1 = 1 / r^2 := by simp [G, V]
  have hd : r*b - (r-1) - V r = r * (b-r) := by unfold V; ring
  rw [hd, S, hf, hg, lam]
  field_simp
  ring

private lemma support_f {r b : ℝ} (hr : 3 ≤ r) (hb : 1 ≤ b) :
    coeff r / (1 + lam r * (b-r) / r) ≤ f (r-1) (r*b) := by
  have ha : 0 < r - 1 := by linarith
  have he : 0 < r*b - (r-1) := by nlinarith
  have hq := supporting_denom_pos hr hb
  have h := quadratic ha (supportV_pos hr) he (1 + lam r * (b-r) / r)
  have hf : F (r-1) (V r) 1 = (r-1) * coeff r := F_one _ _
  rw [support_scale hr b, hf, F_one] at h
  apply (div_le_iff₀ hq).mpr
  apply (mul_le_mul_iff_of_pos_left (mul_pos ha hq)).mp
  linarith only [h]

private lemma support_square {r : ℝ} (hr : 3 ≤ r) (m b : ℝ) :
    (V r + r * (m-r) + (1 - V r * lam r / r) * (b-r)) *
      (1 + lam r * (b-r) / r) + omegaC r * (b-r)^2 ≤ Q r m b := by
  have hr' : 0 < r := by linarith
  apply sub_nonneg.mp
  convert sq_nonneg (m-r - lam r * (b-r)/2) using 1
  unfold Q omegaC V
  field_simp
  ring

theorem supporting {r m b : ℝ} (hr : 3 ≤ r) (hb : 1 ≤ b) :
    coeff r * (V r + r * (m-r) + (1 - V r * lam r / r) * (b-r) +
      omegaC r * (b-r)^2 / (1 + lam r * (b-r)/r)) ≤ f (r-1) (r*b) * Q r m b := by
  have hq := supporting_denom_pos hr hb
  have hQ : 0 ≤ Q r m b := by
    unfold Q
    nlinarith [sq_nonneg (m-r/2), sq_nonneg (r-3)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (support_f hr hb) hQ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (coeff_pos hr).le
  rw [add_mul, div_mul_cancel₀ _ hq.ne']
  exact support_square hr m b

end SparseDet
