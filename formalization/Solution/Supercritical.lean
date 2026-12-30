module

public import Solution.EndpointLower
public import Solution.ForwardUpper
public import Solution.EarlyCost

/-! The full supercritical clause of the reviewed theorem, in both drift directions. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


open Spectrum Spectrum.Forward
variable {L T : ℝ} {a c : ℝ → ℝ}

theorem positive_rate (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hp : Positive L a) (ht : tauReal L a < T) :
    ExponentialRate L a c T (Forward.rate L a T) := by
  have hm := (drift_sign hL ha.continuousOn).mpr (.inl hp)
  have hT := (tauReal_pos hL ha.continuousOn (.inl hp)).trans ht
  obtain ⟨B⟩ := exists_band hL ha hc (δ := 0) (by rwa [add_zero])
  intro ε hε
  refine Eventually.and ?_ (Forward.upper B hp ht hε)
  by_cases hs : ∃ w ∈ Ioo 0 (m L a), T < speed L a w
  · obtain ⟨w,hw,h⟩ := hs
    obtain ⟨I⟩ := interior_choice B ht hε hw h
    exact Interior.lower B hT I
  push Not at hs
  exact Endpoint.lower B ht hs hε

theorem supercritical (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    ∀ T : ℝ, 0 < T → uniformTime L a c < ENNReal.ofReal T →
      ∃ r : ℝ, r < 0 ∧ ExponentialRate L a c T r := by
  intro T hT ht
  rcases (m_nonneg hL ha.continuousOn).eq_or_lt with hz|hm
  · rw [(zero_threshold L a c hL ha hc hz.symm).1] at ht
    exact False.elim (not_top_lt ht)
  rcases (drift_sign hL ha.continuousOn).mp hm with hp|hn
  · rw [(positive_threshold L a c hL ha hc hp).1, tau_of_sign ha.continuousOn (.inl hp),
      ENNReal.ofReal_lt_ofReal_iff hT] at ht
    exact ⟨_,rate_neg hL ha.continuousOn hm ht,positive_rate hL ha hc hp ht⟩
  exact negative_supercritical hL ha hc hn hT ht

end BoundaryControl.Proof
