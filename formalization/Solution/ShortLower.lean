module

public import Solution.ShortIsolation

/-! The endpoint lower estimate, with the true drift and no sign assumption on its interior. -/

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


namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem right_lower (B : Band L a c 0) (H : Shift L a c b f μ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (Real.exp ((peak L a c T Ω - F b L-ε)/h)) ≤ cost L b f h T := by
  obtain ⟨E,he,hp⟩ := (J.peak_greatest B).1
  change action L a c T Ω E = peak L a c T Ω at hp
  have he' := B.m_pos.trans_le he.1
  have hT := J.ht
  obtain ⟨δ,hd,hd',hx⟩ := trial_action B.hL B.ha.continuousOn 0 he.1
    (show 0 < ε/6 by positivity)
  let η := min δ (ε/6/T)
  have hn : 0 < η := lt_min hd (by positivity)
  obtain ⟨M,_,hm⟩ := exists_p_bound B.ha.continuousOn
  obtain ⟨K,hK,hk⟩ := leverage_bound J.hΩ (show 0 < E+1 by positivity)
  let X := B.tailFactor δ^2*(K * B.lowerFactor 0 M) * (Real.sqrt L * Real.sqrt T)
  have hs : peak L a c T Ω - F b L-ε < peak L a c T Ω - F b L-ε/2 := by linarith
  have hu := stages_iff.mp (J.uniform B (E+1) (show 0 < ε/6 by positivity))
  filter_upwards [poly_exp_gap hs X 4,edge_level B he hn hd,
    reaction_small H.hf.continuousOn,B.eventually_gap,self_mem_nhdsWithin,hu,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds B.hL).filter_mono nhdsWithin_le_nhds]
    with h hg hlev hf hq (hh : 0 < h) hu h₁ h₂
  let G : Gapped L a c h := ⟨B,hh,hq⟩
  obtain ⟨i,hi,x,hxx,hx',hφ,hv⟩ := hlev
  have hi' := hi.trans_le (min_le_left _ _)
  have hi'' : T*|i.energy-E| < ε/6 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hT).mp (hi.trans_le (min_le_right _ _))
  have he₁ := G.positive i
  have he₂ : i.energy ≤ E+1 := by linarith [(abs_lt.mp hi').2]
  have hw := G.tail_lower hd i hi' hxx
    (fun y hy => le_trans (by linarith [show η ≤ δ from min_le_left _ _]) (hv y hy)) hφ
  have hv' := hx E x (by simpa using hd) (Ioo_subset_Icc_self hxx) hx'
  have hc := gain_dist J.ht (fun _ _ => J.gain_inc B) he₁.le he'.le
  let r := gainLimit L a c T Ω i.energy-ε/6
  have hr : ∀ᶠ S : Finset (Level L a c h) in atTop, r ≤ gain S T Ω i.energy := by
    filter_upwards [hu] with S hS
    have hh : |gain S T Ω i.energy - gainLimit L a c T Ω i.energy| ≤ ε/6 :=
      hS i.energy ⟨he₁.le,he₂⟩
    unfold r
    linarith [(abs_le.mp hh).1]
  have hp' : peak L a c T Ω - F b L-ε/2 + F b L ≤
      P L a + r - 2 * tailAction L a E δ x := by
    unfold action at hp
    unfold BoundaryControl.G at hv'
    unfold r
    linarith [(abs_le.mp hc).1]
  by_contra! hn
  have hl := H.lower hh (Real.exp_pos _).le hn.le
  exact hg.not_ge (lower_isolation G H hf J.hΩ J.ht.le (Real.exp_pos _).le hl i hr
    (sq_nonneg _) hK (hk _ he₁ he₂) h₁.le h₂.le hm hp' hw)

end Timing

end BoundaryControl.Proof.Short
