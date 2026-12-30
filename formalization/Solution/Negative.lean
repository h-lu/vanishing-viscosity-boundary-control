module

public import Solution.ReverseLower

/-! The negative-drift uniform threshold and the two-sided long-time exponential law of Theorem 1.1. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


open Spectrum

variable {L T : ℝ} {a c : ℝ → ℝ}

theorem negative_rate (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hn : Negative L a) (ht : tauReal L a < T) :
    ExponentialRate L a c T (reverseRate L a T) := by
  have hm := (drift_sign hL ha.continuousOn).mpr (.inr hn)
  obtain ⟨B⟩ := exists_band hL ha hc (δ := 0) (by rwa [add_zero])
  exact reverse_rate B hn ht

theorem negative_threshold (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    Negative L a →
      IsGreatest (timeValues L a) (starTime L a) ∧
      uniformTime L a c = ENNReal.ofReal (starTime L a) ∧
      ENNReal.ofReal (Real.sqrt 2) * tau L a ≤ uniformTime L a c := by
  intro hn
  have ha' := ha.continuousOn
  have hm := (drift_sign hL ha').mpr (.inr hn)
  have hp := tauReal_pos hL ha' (.inr hn)
  have ht := tauReal_lt_star hL ha' hm
  have hz := reverse_zero hL ha' hm
  have hr := reverse_antitone hL ha' hm
  have he : uniformTime L a c = ENNReal.ofReal (starTime L a) := by
    apply le_antisymm
    · have ht' : Tendsto ENNReal.ofReal (𝓝[>] (starTime L a))
          (𝓝 (ENNReal.ofReal (starTime L a))) :=
        ENNReal.continuous_ofReal.continuousWithinAt
      apply ge_of_tendsto ht'
      filter_upwards [self_mem_nhdsWithin] with t (h : starTime L a < t)
      exact time_le_of_decay (hp.trans (ht.trans h)) ((hr h).trans_eq hz)
        (negative_rate hL ha hc hn (ht.trans h))
    · have ht' : Tendsto ENNReal.ofReal (𝓝[<] (starTime L a))
          (𝓝 (ENNReal.ofReal (starTime L a))) :=
        ENNReal.continuous_ofReal.continuousWithinAt
      apply le_of_tendsto ht'
      filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with
        t (h : t < starTime L a) h'
      exact time_ge_of_growth hL ha (hp.trans h') (hz.symm.trans_lt (hr h))
        (negative_rate hL ha hc hn h')
  exact ⟨star_greatest hL ha' hm,he,(sqrt_two_mul_tau_le_star hL ha' hn).trans_eq he.symm⟩

theorem negative_supercritical (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hn : Negative L a)
    (hT : 0 < T) (ht : uniformTime L a c < ENNReal.ofReal T) :
    ∃ r : ℝ, r < 0 ∧ ExponentialRate L a c T r := by
  have ha' := ha.continuousOn
  have hm := (drift_sign hL ha').mpr (.inr hn)
  rw [(negative_threshold L a c hL ha hc hn).2.1,ENNReal.ofReal_lt_ofReal_iff hT] at ht
  exact ⟨_,(reverse_antitone hL ha' hm ht).trans_eq (reverse_zero hL ha' hm),
    negative_rate hL ha hc hn ((tauReal_lt_star hL ha' hm).trans ht)⟩

end BoundaryControl.Proof
