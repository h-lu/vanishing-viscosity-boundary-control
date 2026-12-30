module

public import Solution.LeftSum

/-! The signed short-time upper estimate at all points of the physical interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {σ K : ℝ} {z : ℂ}
open Contour

variable {d σ γ X τ : ℝ} {ζ : ℂ}
open Bend


namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem left_point (B : Band L a c 0) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 L, pointBound L a c h T x
      (Real.exp ((baseGain L a c T Ω + 2*loss L a c T Ω + ε + P x a)/h)) := by
  obtain ⟨σ,hs,hσ⟩ := exists_between J.high
  obtain ⟨d,hd,hd',hr⟩ := J.vertex_choice B hs (half_pos hε)
  obtain ⟨γ,hγ,hm⟩ := J.spare B hs
  obtain ⟨K,hK,hb⟩ := kernel_bound J.hΩ hd hσ
  let X := costFactor γ * (2*K*B.pref*Real.exp (2*γ))
  have hX : 0 < X := mul_pos (costFactor_pos hγ)
    (mul_pos (mul_pos (by positivity) B.pref_pos) (Real.exp_pos _))
  let r := baseGain L a c T Ω + loss L a c T Ω + ε/2
  have hl : loss L a c T Ω + r < baseGain L a c T Ω + 2*loss L a c T Ω + ε := by
    unfold r; linarith
  have hg := poly_exp_gap hl (48*X*Real.sqrt T) 1
  have hu := stages_iff.mp (((J.ready B hs hσ).and hr).and hm)
  filter_upwards [hg,hu,self_mem_nhdsWithin,B.eventually_gap,
    (eventually_lt_nhds (div_pos B.gap_pos B.npos)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h hg hu (hh : 0 < h) hq hu' hh' x hx
  let G : Gapped L a c h := ⟨B,hh,hq⟩
  have hN := ((lt_div_iff₀ B.npos).mp hu').le
  rw [pow_one] at hg
  apply point_ready G hx hX.le hg.le (σ := σ)
  have ht := Prefix.Y_estimate G hN hx (div_pos hγ (mul_pos (by norm_num : (0:ℝ) < 2) J.hΩ))
  filter_upwards [G.cofinal.eventually hu,ht] with R hR ht
  obtain ⟨⟨⟨⟨A⟩,hbud⟩,hr⟩,hm⟩ := hR
  refine ⟨A,hbud,fun z hz => ?_⟩
  exact left_sum_bound G A hK hb hd hd' (J.span_pos.trans hs) hh'.le hγ hr hm ht hx hz

end Timing

end BoundaryControl.Proof.Short
