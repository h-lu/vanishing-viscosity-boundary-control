module

public import Solution.Estimate
public import Solution.Modal
public import Solution.WeakPairs

/-! The fixed-viscosity conjunct of Theorem 1.1. The same input satisfies the full weak equation and all finite terminal tests. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T h : ℝ} {a b c : ℝ → ℝ}

theorem observation_bound (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (ha : ContinuousOn a (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q, weakPairs L T h a b p q → ‖q‖ ≤ C * ‖p‖ := by
  obtain ⟨W, hc⟩ := Carleman.exists_weight hL hT hh ha hb
  refine ⟨Real.sqrt (2 + 2*(L+1)) / W.initial,
    div_nonneg (Real.sqrt_nonneg _) W.initial_pos.le, ?_⟩
  rintro p q ⟨J,hj,hp,ho,hq⟩
  have he := W.observation_estimate hj ha hb hc
  rw [← norm_square q hq, ← norm_square p.1 hp, ← norm_square p.2 ho] at he
  have hp₁ : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hp₂ : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ W.initial_pos, mul_comm ‖q‖]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg p))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), add_mul]
  exact he.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp₁ _) (by norm_num))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp₂ _) (by positivity)))

theorem bounded_weak_controls (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContinuousOn c (Icc 0 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y₀ : Data L, ∃ f : Data T,
      ‖f‖ ≤ C * ‖y₀‖ ∧ ∃ y, WeakNullTrajectory L a c h T y₀ f y := by
  obtain ⟨C, hC, hb⟩ := observation_bound hL hT hh ha.continuousOn (lower_cont hL ha hc)
  refine ⟨C, hC, fun y₀ => ?_⟩
  obtain ⟨ℓ,hℓ,he⟩ := (weak_linear L T h a (lower L a c)).extend hC hb y₀
  obtain ⟨y,f,hf,hpair⟩ := represent_pair ℓ
  refine ⟨f, hf.trans hℓ, y, weak_from_pairing hL hT ha hc ?_⟩
  intro p q hp
  rw [← hpair]
  exact he p q hp

theorem cost_le_of_controls {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ y₀ : Data L, ∃ f : Data T, ‖f‖ ≤ C * ‖y₀‖ ∧ TerminalZero L a c h T y₀ f) :
    cost L a c h T ≤ ENNReal.ofReal C := by
  refine iSup_le fun y₀ => iSup_le fun hy => ?_
  obtain ⟨f, hf, ht⟩ := hc y₀
  exact iInf_le_of_le f (iInf_le_of_le ht
    (ENNReal.ofReal_le_ofReal (hf.trans (mul_le_of_le_one_right hC hy))))

/-- The entire first conjunct, with a common control in both identities. -/
theorem fixed_viscosity (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    ∀ h : ℝ, 0 < h → ∀ T : ℝ, 0 < T →
      NullControllable L a c h T ∧ cost L a c h T < ⊤ := by
  intro h hh T hT
  obtain ⟨C, hC, he⟩ := bounded_weak_controls hL hT hh ha hc.continuousOn
  constructor
  · intro y₀
    obtain ⟨f, _, y, hw⟩ := he y₀
    exact ⟨f, weak_implies_terminal hL hh ha hw, y, hw⟩
  · refine lt_of_le_of_lt (cost_le_of_controls hC ?_) ENNReal.ofReal_lt_top
    intro y₀
    obtain ⟨f, hf, y, hw⟩ := he y₀
    exact ⟨f, hf, weak_implies_terminal hL hh ha hw⟩

end BoundaryControl.Proof
