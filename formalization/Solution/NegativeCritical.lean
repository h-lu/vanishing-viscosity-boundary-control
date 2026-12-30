module

public import Solution.WindowBrackets
public import Solution.Negative

/-! Negative drift at the uniform time, with the full maximizing set including both endpoints. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


theorem negative_critical (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hn : Negative L a) :
    ∃ T : ℝ, 0 < T ∧ uniformTime L a c = ENNReal.ofReal T ∧
      ∃ K : ℝ≥0∞, K < ⊤ ∧
        Tendsto (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) (𝓝 K) ∧
        (0 < K ↔ 0 < volume (Z L a)) := by
  have hm := (drift_sign hL ha.continuousOn).mpr (.inr hn)
  obtain ⟨B⟩ := Spectrum.exists_band hL ha hc (δ := 0) (by rwa [add_zero])
  exact ⟨starTime L a,Endpoint.Edge.time_pos B,(negative_threshold L a c hL ha hc hn).2.1,
    Endpoint.Response.cost_limit B hn⟩

end BoundaryControl.Proof
