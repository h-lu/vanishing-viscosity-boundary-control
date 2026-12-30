module

public import Solution.Grouping

/-! A strictly positive time margin on the contour after the transit threshold. Its existence is a consequence of the trace estimates. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

open Contour HalfLine

variable {L h T x t d γ : ℝ} {a c : ℝ → ℝ}
variable {u : Modes L a c h} {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

variable {y : ℝ} {z : ℂ}


structure Margin (L : ℝ) (a c : ℝ → ℝ) (h T d γ : ℝ) : Prop where
  hh : 0 < h
  hT : 0 < T
  hd : 0 < d
  hγ : 0 < γ
  hd' : d ≤ m L a
  scale : h ≤ d
  high : ∀ i : Level L a c h, d < i.energy
  bound : ∀ (S : Finset (Level L a c h)) {y : ℝ} {z : ℂ}, Ray d y z →
    h * gainSum S z ≤ (d+y)*(T-γ) - y*correction L a y

theorem margin_exists (B : Band L a c 0) (ht : tauReal L a < T) :
    ∃ d γ : ℝ, 0 < d ∧ 0 < γ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Margin L a c h T d γ := by
  have ht₀ := (tauReal_pos B.hL B.ha.continuousOn
    ((drift_sign B.hL B.ha.continuousOn).mp B.m_pos)).trans ht
  let γ := (T-tauReal L a)/2
  have hγ : 0 < γ := by unfold γ; linarith
  have he : B.slope 0 0 < T-γ := by rw [B.slope_zero]; unfold γ; linarith
  have hd₀ : Tendsto (B.slope 0) (𝓝[>] (0:ℝ)) (𝓝 (B.slope 0 0)) :=
    (show Continuous (B.slope 0) by unfold Band.slope tilt; fun_prop).continuousWithinAt
  obtain ⟨d,hd,hsmall,hb⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (half_pos B.gap_pos)).filter_mono nhdsWithin_le_nhds).and
      (hd₀.eventually_lt_const he))).exists
  have hd' : d ≤ m L a := by unfold Band.gap at hsmall; linarith [B.m_pos]
  have ht' : Tendsto (fun h => B.slope h d) (𝓝[>] (0:ℝ)) (𝓝 (B.slope 0 d)) :=
    (show Continuous (fun h => B.slope h d) by unfold Band.slope; fun_prop).continuousWithinAt
  refine ⟨d,γ,hd,hγ,?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
    B.eventually_energy,B.gain_estimates,ht'.eventually_lt_const hb] with
    h (hh : 0 < h) hs he' hg hm
  refine ⟨hh,ht₀,hd,hγ,hd',hs.le,fun i => by linarith [he' i,B.gap_pos],?_⟩
  intro S y z r
  exact (hg S r hsmall.le).trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hm.le (add_nonneg hd.le r.hy)) _)

namespace Margin

variable (M : Margin L a c h T d γ)

include M in
theorem positive (i : Level L a c h) : 0 < i.energy := M.hd.trans (M.high i)

include M in
theorem cauchy_le (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) (r : Ray d y z) :
    h * ‖cauchy S Level.energy b z‖ ≤
      Real.exp (((d+y)*(T-γ) - y*correction L a y)/h) * ‖packet S Level.energy h b‖ := by
  have hinj : Function.Injective (Level.energy (L := L) (a := a) (c := c) (h := h)) :=
    fun i j => i.energy_inj j
  have hb := cauchy_bound M.positive hinj M.hh r.re_pos
    (S := S) (fun i _ => r.ne (M.high i)) b
  have hs : 1 ≤ Real.sqrt (2*(z.re/h)) := by
    rw [Real.one_le_sqrt,r.re,← mul_div_assoc,le_div_iff₀ M.hh]
    linarith [M.scale,r.hd,r.hy]
  apply hb.trans
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_div_iff₀ M.hh).mpr
    ((mul_comm (gainSum S z) h).trans_le (M.bound S r))))
    (div_le_self (norm_nonneg _) hs) (by positivity) (Real.exp_pos _).le

end Margin

end BoundaryControl.Proof.Spectrum
