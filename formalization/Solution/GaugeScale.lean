module

public import Solution.ReversedDecay

/-! The gauge in the reversed coordinates tends to the constant exponential on each fixed scale. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Rescale

open Spectrum Turning Short Edge Distribution HalfLine
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {v₁ v₂ q₁ q₂ u₁ u₂ : ℝ → ℝ}


theorem scale_room (hL : 0 < L) (t : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), t ≤ L/h := by
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), h*t ≤ L :=
    (continuous_id.mul continuous_const).continuousWithinAt.tendsto.eventually_le_const (by simpa)
  filter_upwards [ht,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  exact (le_div_iff₀' hp).mpr hh

theorem scale_integral (hL : 0 < L) (hc : ContinuousOn f (Icc 0 L)) (ht : 0 < t) :
    Tendsto (fun h => (∫ x in (0:ℝ)..h*t, f x)/h) (𝓝[>] 0) (𝓝 (t*f 0)) := by
  have hg := hc 0 (left_mem_Icc.mpr hL.le)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : Tendsto (fun h => ∫ x, f (h*x) ∂dx t) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, f 0 ∂dx t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => K) _ _ (integrable_const _)
    · filter_upwards [ae_Icc t] with x hx
      apply hg.tendsto.comp
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [zero_mul] using!
          (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
            tendsto_id.mono_right nhdsWithin_le_nhds).mul_const x
      filter_upwards [scale_room hL t,self_mem_nhdsWithin] with h hl (hh : 0 < h)
      exact Amplitude.scale_mem hh (Icc_subset_Icc_right hl hx)
    · filter_upwards [scale_room hL t,self_mem_nhdsWithin] with h hl (hh : 0 < h)
      exact (integrable_dx ((Amplitude.scale_cont hh hc).mono
        (Icc_subset_Icc_right hl))).aestronglyMeasurable
    filter_upwards [scale_room hL t,self_mem_nhdsWithin] with h hl (hh : 0 < h)
    filter_upwards [ae_Icc t] with x hx
    exact hK _ (Amplitude.scale_mem hh (Icc_subset_Icc_right hl hx))
  rw [int_const_dx ht.le] at hi
  refine hi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [integral_dx ht.le,intervalIntegral.integral_comp_mul_left f hh.ne',mul_zero,
    smul_eq_mul,inv_mul_eq_div]

theorem loss_limit (B : Band L a c 0) (ht : 0 < t) :
    Tendsto (fun h => loss L h a t) (𝓝[>] 0) (𝓝 (Real.exp (-p a L*t))) := by
  have h := (scale_integral B.hL (rev_cont (cont_p B.ha.continuousOn)) ht).neg.rexp
  rw [sub_zero,mul_comm t,← neg_mul] at h
  exact h

end BoundaryControl.Proof.Endpoint.Rescale
