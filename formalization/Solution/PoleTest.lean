module

public import Solution.PolePrefix

/-! Cost lower bound from a positive pole, valid up to an arbitrary error in the exponent. -/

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

variable {y : ℝ}

variable {k η θ U : ℝ}


namespace PoleChoice
variable (D : PoleChoice L a c T y ε)

theorem pole_test (G : Gapped L a c h) (U : PoleLift L a c h D.r D.k)
    (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L) (J : Timing L a c T Ω)
    (hl : 0 < y → loss L a c T Ω < D.η)
    (hp : ∀ x ∈ Icc 0 L, pointBound L a c h T x
      (Real.exp ((baseGain L a c T Ω + 2*loss L a c T Ω + D.η + P x a)/h)))
    (hC : 0 ≤ C) (hc : Bounded L a c b h T C) (S : Finset (Level L a c h)) :
    h * liftProbe S Level.energy Ω h T D.r ≤
      L*(Real.sqrt T * Real.exp ((D.scale Ω + 3*D.η)/h)) +
      Real.exp ((D.k*D.r*trace L a 0 - offset a b y)/h)*(Real.sqrt L*(C*Real.sqrt T)) := by
  obtain ⟨u,g⟩ := groups_realized G.H S (dual S Level.energy Ω h T)
  have ho := obs_bound G J.hΩ J.ht.le g
  rw [← functional_pole G.H U]
  refine test_integral G.H H.hb hC J.ht.le hc g ho U.cont (Real.exp_pos _).le fun x hx => ?_
  rcases lt_or_ge x y with hs|hs
  · exact (D.prefix_bound G U H hy (hl (hx.1.trans_lt hs)) hx hs.le (hp x hx) ho).trans
      (le_add_of_nonneg_right (by positivity))
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (D.suffix_bound G U H hy hx hs) (abs_nonneg _)).trans
    (le_add_of_nonneg_left (by positivity))

theorem bounds_incompatible (Ω : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      L*(Real.sqrt T * Real.exp ((D.scale Ω + 3*D.η)/h)) +
      Real.exp ((D.k*D.r*trace L a 0 - offset a b y)/h)*(Real.sqrt L*
        (Real.exp ((baseGain L a c T Ω + offset a b y-ε)/h)*Real.sqrt T)) <
      Real.exp ((D.scale Ω + 5*D.η)/h) := by
  have hp : D.scale Ω + 3*D.η < D.scale Ω + 5*D.η := by linarith only [D.hη]
  have hs : D.k*D.r*trace L a 0 - offset a b y + (baseGain L a c T Ω + offset a b y-ε) <
      D.scale Ω + 5*D.η := by
    unfold scale
    linarith only [D.small,D.hη,mul_nonneg (mul_pos (zero_lt_one.trans D.hk) D.hr).le
      (trace_nonneg y a 0)]
  have hf : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [exp_gap hp hf (L*Real.sqrt T),exp_gap hs hf (Real.sqrt L*Real.sqrt T)]
    with h h₁ h₂
  rw [add_div _ (baseGain _ _ _ _ _ + _ - ε), Real.exp_add] at h₂
  linarith only [h₁,h₂]

theorem cost_lower (B : Band L a c 0) (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L)
    (J : Timing L a c T Ω) (hg : 0 < baseGain L a c T Ω)
    (hl : 0 < y → loss L a c T Ω < D.η) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal (Real.exp ((baseGain L a c T Ω + offset a b y-ε)/h))
      ≤ cost L b f h T := by
  filter_upwards [gapped_eventually B, pole_exists B H.pos D.hk D.hr D.slow D.below,
    J.left_point B D.hη,stages_iff.mp (D.pole_lower B J hg), D.bounds_incompatible (b := b) Ω]
    with h hG hU hp hd hi
  obtain ⟨G⟩ := hG
  obtain ⟨U⟩ := hU
  obtain ⟨S,hs⟩ := hd.exists
  by_contra! hlt
  have hb := H.lower G.hh (Real.exp_pos _).le hlt.le
  exact hi.not_ge (hs.trans (D.pole_test G U H hy J hl hp (Real.exp_pos _).le hb S))

end PoleChoice

end BoundaryControl.Proof.Short
