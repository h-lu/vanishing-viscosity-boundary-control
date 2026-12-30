module

public import Solution.SmoothedError

/-! Replace the smoothed stress by the wave number under the damped test. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Average

open Spectrum Turning Short Wave
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {J : Patch L a c} {f g : ℝ → ℝ}


theorem number_cont (a : ℝ → ℝ) (y : ℝ) : Continuous (number a y) := by
  unfold number
  fun_prop

namespace Localized

variable (H : Localized J f) (B : Band L a c 0)
include H B


theorem wave_error (hs : J.l < s) (ht : t < J.r) :
    Tendsto (fun p : Stage L a c =>
      (∫ x in Icc s t, smoothed J p.set x * (f x*damper J.deficit p.h x)) -
      (∫ x in Icc s t, number a J.y x * (f x*damper J.deficit p.h x)))
      (stages L a c) (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := H.bound
  apply scaled_zero (K*volume.real (Icc s t))
  intro ε hε
  rw [stages_iff]
  filter_upwards [uniform_stress B J hs ht hε, self_mem_nhdsWithin] with h hp (hh : 0 < h)
  filter_upwards [hp] with S he
  have hc := (H.damped B h).cont
  rw [← integral_sub (((smoothed_cont J hh S).fun_mul hc).integrableOn_Icc)
    (((number_cont a J.y).fun_mul hc).integrableOn_Icc),← Real.norm_eq_abs,← mul_assoc]
  apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
  intro x hx
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul (he x hx) ((H.damped_bound B hh x).trans (hk x))
    (abs_nonneg _) hε.le

omit H in
theorem damper_limit (hx : x ∈ Icc J.l J.r) :
    Tendsto (fun h => number a J.y x * (f x*damper J.deficit h x))
      (𝓝[>] 0) (𝓝 ((Z L a).indicator (fun x => number a J.y x*f x) x)) := by
  by_cases he : x ∈ Z L a
  · simp only [indicator_of_mem he,damper,(J.gap_zero B hx).mpr he,neg_zero,zero_div,
      Real.exp_zero,mul_one]
    exact tendsto_const_nhds
  rw [indicator_of_notMem he]
  have h₁ := lt_of_le_of_ne (J.gap_nonneg B hx) (Ne.symm (mt (J.gap_zero B hx).mp he))
  have h₂ : Tendsto (fun h => damper J.deficit h x) (𝓝[>] 0) (𝓝 0) := by
    simp only [damper,div_eq_mul_inv]
    exact Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (neg_neg_of_pos h₁) tendsto_inv_nhdsGT_zero)
  simpa only [mul_zero] using (h₂.const_mul (f x)).const_mul (number a J.y x)

end Localized

end BoundaryControl.Proof.Endpoint.Average
