module

public import Solution.Localized

/-! Contact weights are asymptotically unchanged by translations on the Poisson scale, locally uniformly. -/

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

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}


theorem damper_one (hh : 0 < h) (hf : 0 ≤ f x) : damper f h x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf) hh.le)

theorem damper_pos (f : ℝ → ℝ) (h x : ℝ) : 0 < damper f h x := Real.exp_pos _

theorem moving (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : Tendsto β l₀ (𝓝 x)) (t : ℝ) :
    Tendsto (fun i => β i + width (α i)*t) l₀ (𝓝 x) := by
  simpa only [zero_mul,add_zero,Function.comp_def] using! hb.add ((width_zero.comp ha).mul_const t)

theorem damper_shift (B : Band L a c 0) (hx : x ∈ Ioo J.l J.r)
    (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : Tendsto β l₀ (𝓝 x)) (t : ℝ) :
    Tendsto (fun i => damper J.deficit (α i) (β i+width (α i)*t) -
      damper J.deficit (α i) (β i)) l₀ (𝓝 0) := by
  obtain ⟨u,hu,hu'⟩ := exists_between hx.1
  obtain ⟨v,hv,hv'⟩ := exists_between hx.2
  obtain ⟨K,hK,h⟩ := damper_lip (J.gap_smooth B) (fun _ h => J.gap_nonneg B h) hu hv'
  have ht := ((width_small.comp ha).const_mul K).mul_const |t|
  simp only [Function.comp_def,mul_zero,zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [ha.eventually h,ha.eventually self_mem_nhdsWithin,
    hb.eventually (Icc_mem_nhds hu' hv), (moving ha hb t).eventually (Icc_mem_nhds hu' hv)]
    with i hi (hh : 0 < α i) h₁ h₂
  rw [Real.norm_eq_abs]
  apply (hi _ h₁ _ h₂).trans_eq
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (width_pos hh)]
  ring

namespace Localized

variable (H : Localized J f) (B : Band L a c 0)
include H B


theorem shift (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : Tendsto β l₀ (𝓝 x)) (t : ℝ) :
    Tendsto (fun i => f (β i+width (α i)*t)*damper J.deficit (α i) (β i+width (α i)*t) -
      f (β i)*damper J.deficit (α i) (β i)) l₀ (𝓝 0) := by
  let γ i := β i+width (α i)*t
  have hc : Tendsto γ l₀ (𝓝 x) := moving ha hb t
  have hp : ∀ᶠ i in l₀, 0 < α i := ha.eventually self_mem_nhdsWithin
  by_cases he : f x = 0
  · have ht := (H.cont.continuousAt.tendsto.comp hc).abs.add
      (H.cont.continuousAt.tendsto.comp hb).abs
    rw [he,abs_zero,add_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hp] with i hi
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (H.damped_bound B hi _) (H.damped_bound B hi _))
  have hx := H.interior he
  have h₁ := (H.cont.continuousAt.tendsto.comp hc).sub (H.cont.continuousAt.tendsto.comp hb)
  rw [sub_self] at h₁
  have h₂ : Tendsto (fun i => (f (γ i)-f (β i))*damper J.deficit (α i) (γ i))
      l₀ (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto _ _ (𝓝 (0:ℝ)) from by
      simpa only [abs_zero] using h₁.abs)
    filter_upwards [hp,hc.eventually (Icc_mem_nhds hx.1 hx.2)] with i hi hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damper_pos _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (damper_one hi (J.gap_nonneg B hu))
  have h₃ := h₂.add ((H.cont.continuousAt.tendsto.comp hb).mul (damper_shift B hx ha hb t))
  rw [mul_zero,add_zero] at h₃
  refine h₃.congr' (Eventually.of_forall fun i => ?_)
  dsimp [γ]
  ring

end Localized

end BoundaryControl.Proof.Endpoint.Average
