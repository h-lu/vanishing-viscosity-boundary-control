module

public import Solution.RateBracket

/-! The remaining short-time and transit-time rates for strictly negative drift, with a strict positive exponent below the uniform threshold. -/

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


theorem Shift.p_eq (H : Shift L a c b f 0) (hx : x ∈ Icc 0 L) :
    p a x = p b x := (H.drift_eq hx).trans (root_zero _ _)

theorem Shift.P_eq (H : Shift L a c b f 0) (hx : x ∈ Icc 0 L) :
    P x a = P x b := by
  apply integral_congr_ae
  exact (ae_Icc x).mono fun y hy => H.p_eq ⟨hy.1,hy.2.trans hx.2⟩

theorem Shift.tau_eq (H : Shift L a c b f 0) :
    tauReal L a = tauReal L b := by
  apply integral_congr_ae
  exact (ae_Icc L).mono fun _ hx => congrArg Inv.inv (H.p_eq hx)

theorem negative_short (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hn : Negative L b)
    (ht : 0 < T) (ht' : T ≤ tauReal L b) :
    ∃ r, ExponentialRate L b f T r := by
  have hm := (drift_sign hL hb.continuousOn).mpr (.inr hn)
  obtain ⟨a,c,H⟩ := shift_exists hL hb hf (le_refl (0:ℝ)) (by rwa [add_zero])
  obtain ⟨B⟩ := H.band
  rw [← H.tau_eq] at ht'
  apply rate_exists
  intro ε hε
  obtain ⟨Ω,J,hl,_⟩ := timing_choice B ht ht' (show 0 < ε/4 by positivity)
  refine ⟨peak L a c T Ω - F b L,(J.right_lower B H hε).and ?_⟩
  apply rate_of_points H (r := peak L a c T Ω - F b L+2*loss L a c T Ω+ε/4)
    (by linarith)
  filter_upwards [J.right_point B (show 0 < ε/4 by positivity)] with h hp x hx
  refine ⟨_,hp _ hx,?_⟩
  rw [H.P_eq hx,H.P_eq (right_mem_Icc.mpr hL.le),F_negative hn hx,
    F_negative hn (right_mem_Icc.mpr hL.le)]
  linarith

theorem negative_subcritical (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hn : Negative L b)
    (ht : 0 < T) (ht' : ENNReal.ofReal T < uniformTime L b f) :
    ∃ r, 0 < r ∧ ExponentialRate L b f T r := by
  have hm := (drift_sign hL hb.continuousOn).mpr (.inr hn)
  have hg := tauReal_lt_star hL hb.continuousOn hm
  have hv := (tauReal_pos hL hb.continuousOn (.inr hn)).trans hg
  rw [(negative_threshold L b f hL hb hf hn).2.1,ENNReal.ofReal_lt_ofReal_iff hv] at ht'
  have hp {s : ℝ} (hs : s < starTime L b) : 0 < reverseRate L b s :=
    (reverse_zero hL hb.continuousOn hm).symm.trans_lt
      (reverse_antitone hL hb.continuousOn hm hs)
  rcases lt_or_ge (tauReal L b) T with hu|hu
  · exact ⟨_,hp ht',negative_rate hL hb hf hn hu⟩
  obtain ⟨s,hs,hs'⟩ := exists_between hg
  obtain ⟨r,hr⟩ := negative_short hL hb hf hn ht hu
  have hq := half_pos (hp hs')
  refine ⟨r,rate_positive hr (sub_pos.mpr (half_lt_self (hp hs'))) ?_,hr⟩
  filter_upwards [negative_rate hL hb hf hn hs _ hq] with h hh
  exact hh.1.trans (cost_antitone hL hb ht.le (hu.trans hs.le))

end BoundaryControl.Proof.Short
