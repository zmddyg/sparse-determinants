module

public import SparseDet.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! A finite-interval version of the resolvent argument. -/

noncomputable section
open Real Set
namespace SparseDet

theorem shift_pos {a z t : ℝ} (ha : 0 < a) (hz : 0 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < shift a t z := by
  unfold shift
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h]; simpa using ha
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) ha.le, mul_pos h hz]

theorem hasDeriv_shift_rem {a z t : ℝ} (ha : 0 < a) (h : 0 < shift a t z) :
    HasDerivAt (fun s => remLog a (shift a s z))
      (t / a * ((z - a)^2 / shift a t z)) t := by
  have hd : HasDerivAt (fun s => shift a s z) (z-a) t := by
    simpa [shift] using (((hasDerivAt_id' t).mul_const (z-a)).const_add a)
  have hg := ((hd.sub_const a).div_const a).sub
      ((hd.div_const a).log (div_pos h ha).ne')
  convert hg using 1
  · rfl
  have hh := h.ne'
  field_simp
  unfold shift
  ring

end SparseDet
