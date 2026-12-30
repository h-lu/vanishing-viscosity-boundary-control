module

public import Solution.CriticalBrackets

/-! Finite and strictly positive unweighted cost limit at the positive-drift uniform time. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}


theorem extended_limit {f : ℝ → ℝ≥0∞} (hK : 0 ≤ K)
    (hl : ∀ C : ℝ, 0 ≤ C → C < K → ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal C < f h)
    (hu : ∀ C : ℝ, K < C → ∀ᶠ h in 𝓝[>] (0:ℝ), f h ≤ ENNReal.ofReal C) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal K)) := by
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨C,hC,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hv
    exact (hl C hC (lt_of_not_ge (fun he => h₂.not_ge (ENNReal.ofReal_le_ofReal he)))).mono
      fun _ h => h₁.trans h
  intro v hv
  obtain ⟨C,hC,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hv
  have hp : 0 < C := lt_of_le_of_lt hK
    (lt_of_not_ge (fun he => h₁.not_ge (ENNReal.ofReal_le_ofReal he)))
  exact (hu C ((ENNReal.ofReal_lt_ofReal_iff hp).mp h₁)).mono fun _ h => h.trans_lt h₂

theorem positive_limit (D : Scaling L a c) (hp : Positive L a) :
    Tendsto (fun h => cost L a c h (tauReal L a)) (𝓝[>] (0:ℝ))
      (𝓝 (ENNReal.ofReal (critical (a 0)))) :=
  extended_limit (critical_pos (hp _ (left_mem_Icc.mpr D.B.hL.le))).le
    (fun _ => D.lower hp) (fun _ => D.upper hp)

end BoundaryControl.Proof.Critical

namespace BoundaryControl.Proof

theorem positive_critical (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hp : Positive L a) :
    ∃ T : ℝ, 0 < T ∧ uniformTime L a c = ENNReal.ofReal T ∧
      ∃ K : ℝ≥0∞, K < ⊤ ∧
        Tendsto (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) (𝓝 K) ∧ 0 < K := by
  have hm := (drift_sign hL ha.continuousOn).mpr (.inl hp)
  obtain ⟨B⟩ := Spectrum.exists_band hL ha hc (δ := 0) (by rwa [add_zero])
  obtain ⟨D⟩ := Critical.scaling_exists B
  exact ⟨tauReal L a,tauReal_pos hL ha.continuousOn (.inl hp),
    (positive_threshold L a c hL ha hc hp).1.trans (tau_of_sign ha.continuousOn (.inl hp)),
    _,ENNReal.ofReal_lt_top,Critical.positive_limit D hp,
    ENNReal.ofReal_pos.mpr (Critical.critical_pos (hp _ (left_mem_Icc.mpr hL.le)))⟩

end BoundaryControl.Proof
