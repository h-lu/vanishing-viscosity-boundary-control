module

public import Solution.WaveIntegral

/-! The damped local spectral trace converges to Lebesgue integration on the contact set. -/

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

namespace Localized

variable (H : Localized J f) (B : Band L a c 0)
include H B


theorem contact_integral (hs : J.l < s) (ht : t < J.r) (hf : ∀ x, f x ≠ 0 → x ∈ Icc s t) :
    Tendsto (fun h => ∫ x in Icc s t, number a J.y x * (f x*damper J.deficit h x))
      (𝓝[>] 0) (𝓝 (∫ x in Z L a, number a J.y x * f x)) := by
  have hz := Z_compact B.hL B.ha.continuousOn (by simpa using B.low)
  have hi : ∀ x ∉ Icc s t, (Z L a).indicator (fun x => number a J.y x * f x) x = 0 := by
    intro x hx
    have hx' : f x = 0 := not_ne_iff.mp fun h => hx (hf x h)
    simp [indicator,hx']
  rw [← integral_indicator hz.measurableSet,← setIntegral_eq_integral_of_forall_compl_eq_zero hi]
  obtain ⟨K,hK,hk⟩ := H.bound
  obtain ⟨M,hM,hm⟩ := parameters B J
  have hin := Icc_subset_Icc hs.le ht.le
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M*K) _ _
    (integrableOn_const measure_Icc_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact damper_limit B (hin hx)
  · filter_upwards with h
    exact ((number_cont a J.y).fun_mul (H.damped B h).cont).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hp := hm x (hin hx)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp.freq]
  exact mul_le_mul hp.kMax ((H.damped_bound B hh _).trans (hk _))
    (abs_nonneg _) (zero_le_one.trans hM)

theorem trace_limit :
    Tendsto (fun p : Stage L a c => pairTrace J (fun x => f x*damper J.deficit p.h x) p.set)
      (stages L a c) (𝓝 ((∫ x in Z L a, number a J.y x * f x) / Real.pi)) := by
  obtain ⟨s,t,hs,_,ht,hf⟩ := H.cut
  have h₁ := (H.contact_integral B hs ht hf).comp (stage_h (L := L) (a := a) (c := c))
  have h₂ := H.wave_error B hs ht
  have h₃ := H.pair_error B hf
  have hl := ((h₁.add h₂).sub h₃).div_const Real.pi
  rw [add_zero,sub_zero] at hl
  refine hl.congr' (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply]
  field_simp [Real.pi_pos.ne']
  ring

end Localized

end BoundaryControl.Proof.Endpoint.Average
