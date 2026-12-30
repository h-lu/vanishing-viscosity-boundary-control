module

public import Solution.DualTest

/-! Reserving two units of scaled time for an integrable bound on the imaginary axis. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}


def smooth (z : ℂ) := dslope (fun y : ℂ => 1-Complex.exp (-y)) 0 z

theorem smooth_entire : Differentiable ℂ smooth := by
  have hf : Differentiable ℂ (fun y : ℂ => 1-Complex.exp (-y)) := by fun_prop
  exact fun z => ((hf.analyticAt z).dslope _).differentiableAt

theorem smooth_zero : smooth 0 = 1 := by
  have hd := ((hasDerivAt_id' (0:ℂ)).neg.cexp.const_sub 1)
  rw [smooth,dslope_same]
  simpa only [Pi.neg_apply,neg_zero,Complex.exp_zero,one_mul,neg_neg] using hd.deriv

theorem smooth_eq (hz : z ≠ 0) : smooth z = (1-Complex.exp (-z))/z := by
  simp [smooth,dslope_of_ne _ hz,slope_def_field]

theorem smooth_small (hz : ‖z‖ ≤ 1) : ‖smooth z‖ ≤ 2 := by
  by_cases hn : z = 0
  · simp [hn,smooth_zero]
  rw [smooth_eq hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),norm_sub_rev]
  simpa only [norm_neg] using Complex.norm_exp_sub_one_le (x := -z) (by simpa)

theorem smooth_bound : ‖smooth z‖ * ‖z‖ ≤ 1+Real.exp (-z.re) := by
  by_cases hn : z = 0
  · simp [hn]
  rw [smooth_eq hn,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  simpa only [norm_one,Complex.norm_exp,neg_re] using norm_sub_le (1:ℂ) (Complex.exp (-z))

theorem smooth_axis (hz : z.re = 0) :
    ‖smooth z‖^2 ≤ 8/(1+z.im^2) := by
  have hn : ‖z‖^2 = z.im^2 := by rw [Complex.sq_norm]; simp [Complex.normSq_apply,hz,sq]
  rw [le_div_iff₀ (by positivity),← hn]
  rcases le_total ‖z‖ 1 with h|h
  · have hv := pow_le_pow_left₀ (norm_nonneg _) (smooth_small h) 2
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) h (n := 2))
      (sq_nonneg ‖smooth z‖)]
  have hs := smooth_bound (z := z)
  rw [hz,neg_zero,Real.exp_zero] at hs
  have hv := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs 2
  rw [mul_pow] at hv
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h (n := 2)) (sq_nonneg ‖smooth z‖)]

theorem smooth_ne (hz : 0 < z.re) : smooth z ≠ 0 := by
  have hn : z ≠ 0 := fun he => by simp [he] at hz
  rw [smooth_eq hn]
  apply div_ne_zero _ hn
  apply sub_ne_zero.mpr
  intro he
  have hx := congrArg norm he
  rw [norm_one,Complex.norm_exp,neg_re] at hx
  exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)).ne hx.symm

theorem smooth_inverse (hv : 0 < v) (hz : v ≤ z.re) :
    ‖(smooth z)⁻¹‖ ≤ ‖z‖ / (1-Real.exp (-v)) := by
  have hn : z ≠ 0 := fun he => by simp [he] at hz; linarith
  have hp : 0 < 1-Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [norm_inv,smooth_eq hn,norm_div,inv_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) hp
  have hi := norm_le_norm_sub_add (1:ℂ) (Complex.exp (-z))
  rw [norm_one,Complex.norm_exp,neg_re] at hi
  linarith [Real.exp_le_exp.mpr (neg_le_neg hz)]

end BoundaryControl.Proof.Short
