module

public import Solution.Fixed
public import Solution.Travel
public import Solution.EarlyCost
public import Solution.Positive
public import Solution.Negative
public import Solution.Subcritical
public import Solution.Supercritical
public import Solution.PositiveCritical
public import Solution.NegativeCritical

/-! The principal theorem in the reviewed model of one-sided boundary control. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl

/-- Theorem 1.1 (thm:time), including (1.6). Coefficients are fixed before h
and T. The critical limit is evaluated at the finite uniform time itself. -/
theorem uniform_boundary_control (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    (∀ h : ℝ, 0 < h → ∀ T : ℝ, 0 < T →
      NullControllable L a c h T ∧ cost L a c h T < ⊤) ∧
    (∀ T : ℝ, 0 < T →
      (InviscidNullControllable L a c T ↔ tau L a / 2 ≤ ENNReal.ofReal T)) ∧
    (m L a = 0 → uniformTime L a c = ⊤ ∧ tau L a = ⊤) ∧
    (Positive L a → uniformTime L a c = tau L a ∧ tau L a < ⊤) ∧
    (Negative L a →
      IsGreatest (timeValues L a) (starTime L a) ∧
      uniformTime L a c = ENNReal.ofReal (starTime L a) ∧
      ENNReal.ofReal (Real.sqrt 2) * tau L a ≤ uniformTime L a c) ∧
    (∀ T : ℝ, 0 < T → ENNReal.ofReal T < uniformTime L a c →
      ∃ r : ℝ, 0 < r ∧ ExponentialRate L a c T r) ∧
    (∀ T : ℝ, 0 < T → uniformTime L a c < ENNReal.ofReal T →
      ∃ r : ℝ, r < 0 ∧ ExponentialRate L a c T r) ∧
    (uniformTime L a c < ⊤ →
      ∃ T : ℝ, 0 < T ∧ uniformTime L a c = ENNReal.ofReal T ∧
      ∃ K : ℝ≥0∞, K < ⊤ ∧
        Tendsto (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) (𝓝 K) ∧
        (Positive L a → 0 < K) ∧ (Negative L a → (0 < K ↔ 0 < volume (Z L a)))) := by
  refine ⟨Proof.fixed_viscosity L a c hL ha hc, Proof.inviscid_threshold L a c hL ha,
    Proof.zero_threshold L a c hL ha hc, Proof.positive_threshold L a c hL ha hc,
    Proof.negative_threshold L a c hL ha hc, Proof.subcritical L a c hL ha hc,
    Proof.supercritical L a c hL ha hc, ?_⟩
  intro hfinite
  rcases (Proof.m_nonneg hL ha.continuousOn).eq_or_lt with hz | hm
  · exact False.elim (hfinite.ne (Proof.zero_threshold L a c hL ha hc hz.symm).1)
  have h₀ : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  rcases (Proof.drift_sign hL ha.continuousOn).mp hm with hp | hn
  · obtain ⟨T, ht, he, K, hk, hl, hpos⟩ := Proof.positive_critical L a c hL ha hc hp
    exact ⟨T, ht, he, K, hk, hl, fun _ => hpos, fun hn =>
      False.elim (not_lt_of_ge (hp 0 h₀).le (hn 0 h₀))⟩
  · obtain ⟨T, ht, he, K, hk, hl, hiff⟩ := Proof.negative_critical L a c hL ha hc hn
    exact ⟨T, ht, he, K, hk, hl, fun hp =>
      False.elim (not_lt_of_ge (hp 0 h₀).le (hn 0 h₀)), fun _ => hiff⟩

end BoundaryControl
