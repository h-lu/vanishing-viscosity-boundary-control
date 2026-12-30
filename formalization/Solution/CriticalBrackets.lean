module

public import Solution.CriticalNumber

/-! Testing the limiting norm from above on every packet and from below on the projections of a single test. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}


namespace Scaling
variable (D : Scaling L a c)
include D


theorem upper (hp : Positive L a) (hK : critical (a 0) < K) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), cost L a c h (tauReal L a) ≤ ENNReal.ofReal K := by
  have h₀ := hp _ (left_mem_Icc.mpr D.B.hL.le)
  obtain ⟨ε,hε,hs⟩ := above_critical h₀ hK
  filter_upwards [stages_iff.mp ((D.frames hp).and (D.compare hp hε))] with h hu
  apply D.sufficient_cost ((critical_pos h₀).trans hK).le
  filter_upwards [hu] with S hS
  refine ⟨hS.1,fun g hg => ?_⟩
  have ht := fraction_upper hg
  obtain ⟨h₁,h₂⟩ := hS.2 g
  have h₃ := mul_le_mul_of_nonneg_right hs.le (sq_nonneg ‖g‖)
  have h₄ := mul_le_mul_of_nonneg_left ((sub_le_iff_le_add.mp (abs_le.mp h₁).2).trans
    (add_le_add le_rfl ht)) (mul_nonneg h₀.le (sq_nonneg K))
  unfold passes
  linarith only [h₃,h₄,(abs_le.mp h₂).2,ht]

theorem projected_power (hp : Positive L a) (hg : g ∈ tests) :
    Tendsto (fun p => power (D.timeKernel p) (D.project p g))
      (stages L a c) (𝓝 (power model g)) ∧
    Tendsto (fun p => power (D.spaceKernel p) (D.project p g))
      (stages L a c) (𝓝 (power model g)) := by
  obtain ⟨C,r,h₁,h₂⟩ := D.joint hp
  have ht := D.project_limit hg
  have hu := (model_cont.tendsto g).comp ht
  have hv (J : Stage L a c → ℝ → ℂ → ℂ) (H : Approaches D.regime J model C r) :
      Tendsto (fun p => power (J p) (D.project p g)) (stages L a c) (𝓝 (power model g)) := by
    have hr := (H.err_zero.mono_left D.finer).mul (ht.norm.pow 2)
    rw [zero_mul] at hr
    have hn : Tendsto (fun p => power (J p) (D.project p g) - power model (D.project p g))
        (stages L a c) (𝓝 0) := by
      apply squeeze_zero_norm' _ hr
      filter_upwards [H.bounds.filter_mono D.finer] with p h
      rw [Real.norm_eq_abs]
      exact power_error h H.limit _
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hn.add hu
  exact ⟨hv _ h₁,hv _ h₂⟩

theorem lower (hp : Positive L a) (hK : 0 ≤ K) (ht : K < critical (a 0)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal K < cost L a c h (tauReal L a) := by
  obtain ⟨g,hg,hv⟩ := below_critical (hp _ (left_mem_Icc.mpr D.B.hL.le)) hK ht
  obtain ⟨hu,hs⟩ := D.projected_power hp hg
  have h₁ := (((D.project_limit hg).norm.pow 2).sub hu).const_mul (a 0*K^2)
  filter_upwards [stages_iff.mp ((D.frames hp).and (h₁.eventually_lt hs hv))] with h he
  obtain ⟨S,H,hS⟩ := he.exists
  exact lt_of_not_ge (fun hn => hS.not_ge (H.necessary hK hn (D.coefficient S g)))

end Scaling

end BoundaryControl.Proof.Critical
