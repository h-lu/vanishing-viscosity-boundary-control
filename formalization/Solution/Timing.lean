module

public import Solution.PositiveGain

/-! Simultaneous control of the product, the auxiliary duration and the small loss of the inversion estimate. -/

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


variable {σ δ γ : ℝ}

structure Timing (L : ℝ) (a c : ℝ → ℝ) (T Ω : ℝ) : Prop where
  ht : 0 < T
  hΩ : 0 < Ω
  low : T/2 < spanLimit L a c Ω
  high : spanLimit L a c Ω < T

def loss (L : ℝ) (a c : ℝ → ℝ) (T Ω : ℝ) := (T-spanLimit L a c Ω)*Ω

theorem timing_choice (B : Band L a c 0) (ht : 0 < T) (ht' : T ≤ tauReal L a)
    (hε : 0 < ε) :
    ∃ Ω, Timing L a c T Ω ∧ loss L a c T Ω < ε ∧ (T < tauReal L a → 0 < baseGain L a c T Ω) := by
  rcases ht'.eq_or_lt with h|h
  · obtain ⟨Ω,hΩ,h₁,h₂,h₃⟩ := choose_span B ht (v := 0) le_rfl
      (ht'.trans_eq (span_zero B).symm) hε
    exact ⟨Ω,⟨ht,hΩ,h₁,h₂⟩,h₃,fun ht => False.elim (ht.ne h)⟩
  obtain ⟨Ω,hΩ,h₁,h₂,h₃,hg⟩ := choose_positive B ht h hε
  exact ⟨Ω,⟨ht,hΩ,h₁,h₂⟩,h₃,fun _ => hg⟩

structure SetUp (S : Finset (Level L a c h)) (T Ω σ : ℝ) where
  G : Gapped L a c h
  hΩ : 0 < Ω
  γ : ℝ
  d : ℝ
  v : ℝ
  b : Level L a c h → ℝ
  gap : v < Ω/2
  M : Prepared S (radius Ω ∘ Level.energy) b h σ d γ v
  A : Multiplier S (radius Ω ∘ Level.energy) b h σ
  duration : σ + 2*h ≤ T

set_option maxHeartbeats 700000 in
theorem setups (B : Band L a c 0) (hΩ : 0 < Ω) (hT : σ < T)
    (hσ : 0 < σ) (hg : 0 < γ) (hg' : 2*γ < σ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h),
      span S Ω ≤ σ-2*γ → Nonempty (SetUp S T Ω σ) := by
  obtain ⟨d,hd,hd'⟩ := exists_between (div_pos (mul_pos hg hΩ) hσ)
  obtain ⟨v,hv,hv'⟩ := exists_between
    (lt_min hd (lt_min (half_pos hΩ) (div_pos (mul_pos hg hd) hσ)))
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ hσ] at hv'
  have hx : σ*v + -γ*d < 0 := by linarith [hv'.2.2]
  have h₁ := exp_gap hx (by norm_num : (0:ℝ) < 1/8) (2*Contour.costFactor γ)
  have h₂ := exp_gap (show -γ*v < 0 by nlinarith) (by norm_num : (0:ℝ) < 1/16) 1
  filter_upwards [gapped_eventually B,h₁,h₂,
    (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (half_pos (sub_pos.mpr hT))).filter_mono nhdsWithin_le_nhds,
    (lateFactor_zero hd hg).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with h hG h₁' h₂' hs ht hf S hb
  obtain ⟨G⟩ := hG
  have M := clearance_of_span G.hh hσ hg hg' hd
    (by rw [mul_comm]; exact (lt_div_iff₀ hσ).mp hd' |>.le)
    (hs.trans hv'.1).le (fun i : Level L a c h => shift_le_radius Ω i.energy)
    (radius_injective Ω G.positive (energy_injective _ _ _ _)) hb
  obtain ⟨b,hb',⟨A⟩⟩ := M.multiplier hf
  simp only [zero_div,Real.exp_zero,mul_one,one_mul] at h₁' h₂'
  refine ⟨⟨G,hΩ,γ,d,v,b,hv'.2.1,⟨M,hs.le,hv'.1.le,?_,h₂'.le⟩,A,by linarith⟩⟩
  apply (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le).trans
  rw [add_div,Real.exp_add] at h₁'
  unfold lateFactor
  linarith only [h₁']

namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem loss_pos : 0 < loss L a c T Ω := mul_pos (sub_pos.mpr J.high) J.hΩ

theorem span_pos : 0 < spanLimit L a c Ω := (half_pos J.ht).trans J.low

theorem ready (B : Band L a c 0) (hσ : spanLimit L a c Ω < σ) (ht : σ < T) :
    ∀ᶠ x in stages L a c, Nonempty (SetUp x.set T Ω σ) ∧
      budget x.set Level.energy Ω σ x.h ≤ 6 * Real.exp (loss L a c T Ω/x.h) := by
  let γ := (σ-spanLimit L a c Ω)/4
  have hg : 0 < γ := by unfold γ; linarith
  have h₁ : spanLimit L a c Ω < σ-2*γ := by unfold γ; linarith
  have h₂ : 2*σ-2*T+spanLimit L a c Ω < spanLimit L a c Ω := by linarith
  have hu := setups B J.hΩ ht (J.span_pos.trans hσ) hg (show 2*γ < σ by linarith [J.span_pos])
  filter_upwards [stage_h.eventually hu,(span_limit B Ω).eventually_le_const h₁,
    (span_limit B Ω).eventually_const_le h₂] with x hx hs hl
  obtain ⟨A⟩ := hx x.set hs
  refine ⟨⟨A⟩,?_⟩
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  change (σ-span x.set Ω)*Ω/(2*x.h) ≤ _
  have hh := A.G.hh
  unfold loss
  rw [div_le_div_iff₀ (by positivity) hh]
  have hle : σ-span x.set Ω ≤ 2*(T-spanLimit L a c Ω) := by linarith [J.high]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle J.hΩ.le) hh.le]

end Timing

end BoundaryControl.Proof.Short
