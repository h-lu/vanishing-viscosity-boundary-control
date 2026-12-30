module

public import Solution.RightSum

/-! The endpoint upper estimate, including the cost of retaining a strictly positive time margin. -/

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


namespace Timing

variable (J : Timing L a c T Ω)
include J

theorem right_point (B : Band L a c 0) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 L, pointBound L a c h T x
      (Real.exp ((peak L a c T Ω + 2*loss L a c T Ω + ε + (P L a-P x a))/h)) := by
  have ht := J.ht
  have hv : 0 < V a L := B.m_pos.trans_le
    (m_le B.ha.continuousOn (right_mem_Icc.mpr B.hL.le))
  obtain ⟨δ,hd,hd'⟩ := exists_between (lt_min (half_pos ht)
    (show 0 < ε/3/(V a L+2*T) by positivity))
  obtain ⟨hδ,ht'⟩ := lt_min_iff.mp hd'
  rw [lt_div_iff₀ (by positivity)] at ht'
  obtain ⟨σ,hs,hσ⟩ := exists_between J.high
  obtain ⟨M,hm,hb⟩ := Q_deriv_bound B
  obtain ⟨K,_,hr⟩ := exists_p_bound B.ha.continuousOn
  let X := rightFactor B δ M K * B.traceBudget
  let s := peak L a c T Ω + ε/3 + δ*(V a L+2*T)
  have hl : loss L a c T Ω + (s+loss L a c T Ω) <
      peak L a c T Ω + 2*loss L a c T Ω + ε := by unfold s; linarith
  have hg := poly_exp_gap hl (48*X*Real.sqrt T) 1
  have hu := stages_iff.mp (((J.ready B hs hσ).and (J.span_le B)).and
    (J.uniform B (V a L) (show 0 < ε/3 by positivity)))
  filter_upwards [hg,hu,self_mem_nhdsWithin,B.eventually_gap,
    (eventually_lt_nhds (div_pos hd B.npos)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h hg hu (hh : 0 < h) hq hu' hh' x hx
  let G : Gapped L a c h := ⟨B,hh,hq⟩
  have hN := ((lt_div_iff₀ B.npos).mp hu').le
  rw [pow_one] at hg
  apply point_ready G hx (show 0 ≤ X from
    mul_nonneg (rightFactor_nonneg B hd hm.le K) B.traceBudget_nonneg) hg.le (σ := σ)
  filter_upwards [G.cofinal.eventually hu] with R hR
  obtain ⟨⟨⟨⟨A⟩,hbud⟩,hspan⟩,hlim⟩ := hR
  refine ⟨A,hbud,fun z hz => ?_⟩
  apply right_sum_bound G J hs hσ A hx hz hh'.le hd hN hm.le (hb h hh hh'.le) hr
  intro i
  exact J.action_shifted B G hspan hlim (G.positive i).le hd.le hδ.le
    (G.energy_shift i (show h*B.N ≤ 2*δ by linarith))

end Timing

end BoundaryControl.Proof.Short
