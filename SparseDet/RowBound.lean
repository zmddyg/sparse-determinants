module

public import SparseDet.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The logarithmic remainder and the loss due to nonuniform row sums. -/

noncomputable section
open Set
namespace SparseDet

/- The rational upper bound for the logarithm touches it at 1. Its error
has derivative with the sign of the cube of the displacement from 1. -/
private def logGap (x : ℝ) : ℝ :=
  x - 1 - 3 * (x - 1)^2 / (2 * (1 + 2*x)) - Real.log x

private theorem logGap_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logGap ((x - 1) * (x - 1)^2 / (x * (1 + 2*x)^2)) x := by
  have h := (hasDerivAt_id' x).sub_const 1
  have hn := (h.fun_pow 2).const_mul 3
  have hd := (((hasDerivAt_id' x).const_mul 2).const_add 1).const_mul 2
  have hp : 0 < 2 * (1 + 2*x) := by positivity
  refine ((h.fun_sub (hn.fun_div hd hp.ne')).fun_sub
    (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
  norm_num
  field_simp
  ring

private theorem logGap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ logGap x := by
  have he : logGap 1 = 0 := by norm_num [logGap]
  rw [← he]
  rcases le_total x 1 with h | h
  · have anti : AntitoneOn logGap (Icc x 1) := by
      have hd : DifferentiableOn ℝ logGap (Icc x 1) := fun _ ht =>
        (logGap_deriv (hx.trans_le ht.1)).differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuousOn
        (hd.mono interior_subset) ?_
      intro t ht
      have ht' : t ∈ Icc x 1 := interior_subset ht
      have ht0 := hx.trans_le ht'.1
      rw [(logGap_deriv ht0).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht'.2) (sq_nonneg _)) (by positivity)
    exact anti (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have mono : MonotoneOn logGap (Ici 1) := by
      have hd : DifferentiableOn ℝ logGap (Ici 1) := fun _ ht =>
        (logGap_deriv (one_pos.trans_le ht)).differentiableAt.differentiableWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuousOn
        (hd.mono interior_subset) ?_
      intro t ht
      have ht' : 1 ≤ t := interior_subset ht
      have ht0 := one_pos.trans_le ht'
      rw [(logGap_deriv ht0).deriv]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _)) (by positivity)
    exact mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

/-- A quadratic lower bound valid on both sides of the expansion point. -/
theorem remLog_lower {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    3 * (z-a)^2 / (2*a*(a+2*z)) ≤ remLog a z := by
  have h := logGap_nonneg (div_pos hz ha)
  unfold logGap at h
  rw [show z / a - 1 = (z-a) / a by field_simp,
    show 1 + 2 * (z/a) = (a+2*z)/a by field_simp] at h
  calc
    _ = 3 * ((z-a)/a)^2 / (2 * ((a+2*z)/a)) := by field_simp
    _ ≤ remLog a z := by unfold remLog; linarith only [h]

theorem f_pos {a z : ℝ} (ha : 0 < a) (hz : a < z) : 0 < f a z := by
  have hz0 := ha.trans hz
  have hd := sub_pos.mpr hz
  exact div_pos (lt_of_lt_of_le (by positivity) (remLog_lower ha hz0)) (by positivity)

private theorem f_deriv {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    HasDerivAt (f a) (((x-a)^2 / (a*x) - 2 * remLog a x) / (x-a)^3) x := by
  have hx0 := ha.trans hx
  have hd := sub_pos.mpr hx
  have h := (hasDerivAt_id' x).sub_const a
  have hl := ((hasDerivAt_id' x).div_const a).log (div_pos hx0 ha).ne'
  refine (((h.div_const a).fun_sub hl).fun_div (h.fun_pow 2)
    (pow_ne_zero 2 hd.ne')).congr_deriv ?_
  norm_num [remLog]
  field_simp

theorem f_anti {a x y : ℝ} (ha : 0 < a) (hx : a < x) (hxy : x ≤ y) :
    f a y ≤ f a x := by
  have hd : DifferentiableOn ℝ (f a) (Ioi a) := fun _ ht =>
    (f_deriv ha ht).differentiableAt.differentiableWithinAt
  have anti : AntitoneOn (f a) (Ioi a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro t ht
    have ht' : a < t := interior_subset ht
    have ht0 := ha.trans ht'
    have hd' := sub_pos.mpr ht'
    rw [(f_deriv ha ht').deriv]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by positivity)
    calc
      _ ≤ 2 * (3 * (t-a)^2 / (2*a*(a+2*t))) := by
        field_simp
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (remLog_lower ha ht0) (by norm_num)
  exact anti hx (hx.trans_le hxy) hxy

theorem rowSlack_pos {r : ℝ} (hr : 3 ≤ r) : 0 < rowSlack r := by
  have ha : 0 < r-1 := by linarith
  have hr0 : 0 < r := by linarith
  rw [rowSlack, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (r-3)]

/- Reversing the two arguments of the logarithmic remainder turns the
lower bound above into an upper bound for the row coefficient. -/
private theorem row_coeff_le {r : ℝ} (hr : 3 ≤ r) :
    r * f (r-1) r ≤ (3*r-2) / (6 * (r-1)^2) := by
  have ha : 0 < r-1 := by linarith
  have hr0 : 0 < r := by linarith
  calc
    _ = 1/(r-1) - r * remLog r (r-1) := by
      rw [f, remLog, remLog, Real.log_div hr0.ne' ha.ne', Real.log_div ha.ne' hr0.ne',
        show r - (r - 1) = 1 by ring, one_pow, div_one]
      field_simp
      ring
    _ ≤ 1/(r-1) - r * (3 * (r-1-r)^2 / (2*r*(r+2*(r-1)))) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (remLog_lower hr0 ha) hr0.le) _
    _ ≤ _ := by
      field_simp
      linarith

theorem row_log {r p : ℝ} (hr : 3 ≤ r) (hp : 1/r ≤ p) :
    Real.log p + (r * f (r-1) r + rowSlack r) * ((p-1)^2 / p) ≤ p-1 := by
  have hr0 : 0 < r := by linarith
  have hp0 := (one_div_pos.mpr hr0).trans_le hp
  have hc : r * f (r-1) r + rowSlack r ≤ 3 / (2 * (r+2)) := by
    unfold rowSlack
    linarith only [row_coeff_le hr]
  rw [← le_sub_iff_add_le']
  calc
    _ ≤ 3 / (2 * (r+2)) * ((p-1)^2 / p) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 3 * (p-1)^2 / (2 * (1+2*p)) := by
      rw [div_mul_div_comm]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith only [(div_le_iff₀ hr0).mp hp]
    _ ≤ p - 1 - Real.log p := by simpa [remLog] using remLog_lower one_pos hp0

end SparseDet
