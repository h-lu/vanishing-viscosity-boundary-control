module

public import Solution.Tail

/-! The full positive-drift time clause of Theorem 1.1 and a one-sided exponential estimate at every strictly later time. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


open Spectrum

variable {L T : ℝ} {a c : ℝ → ℝ}

theorem positive_upper (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hp : Positive L a) (ht : tauReal L a < T) :
    ∃ r : ℝ, r < 0 ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      cost L a c h T ≤ ENNReal.ofReal (Real.exp (r/h)) := by
  have hm := (drift_sign hL ha.continuousOn).mpr (.inl hp)
  obtain ⟨B⟩ := exists_band hL ha hc (δ := 0) (by rwa [add_zero])
  obtain ⟨d,γ,hd,hγ,hb⟩ := margin_exists B ht
  have hs := (lateFactor_zero hd hγ).eventually_le_const zero_lt_one
  have hg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hd
  obtain ⟨r,hr,h₀⟩ := exists_between hg
  have he := exp_gap hr one_pos (Real.sqrt (2*L)*B.pref*Contour.costFactor γ)
  refine ⟨r,h₀,?_⟩
  filter_upwards [hb,hs,he] with h H hs' he'
  apply (H.cost_upper B hp hs').trans
  apply ENNReal.ofReal_le_ofReal
  rw [lateFactor,← mul_assoc,← one_mul (Real.exp (r/h))]
  exact he'.le

theorem positive_decay (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hp : Positive L a) (ht : tauReal L a < T) :
    Tendsto (fun h => cost L a c h T) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨r,hr,hb⟩ := positive_upper hL ha hc hp ht
  have hl : Tendsto (fun h => r/h) (𝓝[>] (0:ℝ)) atBot := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hr
  have hu := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)
  rw [ENNReal.ofReal_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) hb

theorem positive_threshold (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    Positive L a → uniformTime L a c = tau L a ∧ tau L a < ⊤ := by
  intro hp
  refine ⟨le_antisymm ?_ (tau_le_uniform hL ha hc),tau_finite ha.continuousOn (.inl hp)⟩
  rw [tau_of_sign ha.continuousOn (.inl hp)]
  change uniformTime L a c ≤ ENNReal.ofReal (tauReal L a)
  have ht : Tendsto ENNReal.ofReal (𝓝[>] (tauReal L a)) (𝓝 (ENNReal.ofReal (tauReal L a))) :=
    ENNReal.continuous_ofReal.continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with T (hT : tauReal L a < T)
  exact time_le_of_finite ((tauReal_pos hL ha.continuousOn (.inl hp)).trans hT)
    ENNReal.zero_lt_top (positive_decay hL ha hc hp hT)

end BoundaryControl.Proof
