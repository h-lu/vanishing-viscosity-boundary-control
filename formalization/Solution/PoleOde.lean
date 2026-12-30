module

public import Solution.Causal

/-! Comparison for the two real pole responses, forward from zero and backward from infinity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


theorem shaped_limit (S : Finset ι) (hw : ∀ i, 0 < w i) (s : ℝ) :
    Tendsto (shaped S w s) atTop (𝓝 0) := by
  have ht (i : ι) (_ : i ∈ S) :
      Tendsto (fun t => pulse S w t i/(w i-s)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (hw i)))
    simpa only [mul_zero,zero_div] using!
      (((hh.const_mul (reflectOne S w i)).div_const (w i+1)).div_const (w i-s))
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum S ht

theorem shaped_comparison (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hg : ∀ i ∈ S, w i ≠ s) (hs : s*u = 1) (hv : |v| ≤ 1) :
    MonotoneOn (fun t => Real.exp (s*t)*(v*shaped S w s t + u)) (Ici 0) := by
  let f := fun t => Real.exp (s*t)*(v*shaped S w s t + u)
  have hd (t : ℝ) : HasDerivAt f (Real.exp (s*t)*(1-v*∑ i ∈ S, pulse S w t i)) t := by
    convert (((hasDerivAt_id' t).const_mul s).exp.mul
      (((shaped_deriv hg t).const_mul v).add_const u)) using 1
    linear_combination -Real.exp (s*t) * hs
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t).deriv]
  apply mul_nonneg (Real.exp_pos _).le
  apply sub_nonneg.mpr
  apply (le_abs_self _).trans
  rw [abs_mul,← one_mul (1:ℝ)]
  exact mul_le_mul hv (pulse_le S hw hwi (interior_subset ht)) (abs_nonneg _) zero_le_one

theorem shaped_negative (S : Finset ι) (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hs : 0 < s) (ht : 0 ≤ t) : -s ≤ shaped S w (-s⁻¹) t := by
  have hp := inv_pos.mpr hs
  have h := shaped_comparison (S := S) (s := -s⁻¹) (u := -s) (v := -1) hw hwi
    (fun i _ => by linarith [hw i]) (by field_simp) (by simp)
  have hl := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))).mul
    (((shaped_limit S hw (-s⁻¹)).const_mul (-1)).add_const (-s))
  rw [zero_mul] at hl
  have he : Real.exp (-s⁻¹*t)*(-1*shaped S w (-s⁻¹) t + -s) ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop t] with r hr using h ht (ht.trans hr) hr
  linarith [nonpos_of_mul_nonpos_right he (Real.exp_pos _)]

theorem shaped_positive (hw : ∀ i, 1 < w i) (hwi : Function.Injective w)
    (hs : 1 < s) (hg : ∀ i ∈ S, s < w i) (ht : 0 ≤ t) :
    Real.exp (-s*t)*inverse S w s ≤ (s+1)^2 * shaped S w s t + (s+1)^2 + (s+2) := by
  have hp := zero_lt_one.trans hs
  have h := shaped_comparison (S := S) (s := s) (u := s⁻¹) (v := 1)
    (fun i => zero_lt_one.trans (hw i)) hwi
    (fun i hi => (hg i hi).ne') (mul_inv_cancel₀ hp.ne') (by simp)
    (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [mul_zero,Real.exp_zero,one_mul] at h
  have hv : Real.exp (-s*t)*shaped S w s 0 ≤ shaped S w s t + 1 := by
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have hu : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs.le
    exact (le_add_of_nonneg_right (inv_pos.mpr hp).le).trans (h.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (Real.exp_pos _).le))
  have hc := mul_le_mul_of_nonneg_left (pole_start hw hwi hp hg) (Real.exp_pos (-s*t)).le
  have hm := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) ht)
  linarith only [hc,mul_le_mul_of_nonneg_left hv (sq_nonneg (s+1)),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ s+2 by positivity)]

end BoundaryControl.Proof.Short
