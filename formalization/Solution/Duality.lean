module

public import Solution.ModePairs

/-! Exact optimal-control norm as an inequality on the full modal span. This form retains the zero-observation case. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T h C : ℝ} {a c : ℝ → ℝ}

theorem control_of_cost_lt (hC : 0 < C) (hb : cost L a c h T < ENNReal.ofReal C)
    {y₀ : Data L} (hy : ‖y₀‖ ≤ 1) :
    ∃ f : Data T, TerminalZero L a c h T y₀ f ∧ ‖f‖ < C := by
  have h₁ : leastNorm L a c h T y₀ ≤ cost L a c h T :=
    le_iSup_of_le y₀ (le_iSup_of_le hy le_rfl)
  obtain ⟨f,hf⟩ := iInf_lt_iff.mp (h₁.trans_lt hb)
  obtain ⟨ht,hf⟩ := iInf_lt_iff.mp hf
  exact ⟨f, ht, (ENNReal.ofReal_lt_ofReal_iff hC).mp hf⟩

theorem observed_of_cost_lt (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hC : 0 < C) (hb : cost L a c h T < ENNReal.ofReal C)
    {p : Data T} {q : Data L} (hp : modalPairs L a c h T p q) : ‖q‖ ≤ C * ‖p‖ := by
  by_cases hn : q = 0
  · rw [hn, norm_zero]
    positivity
  have hq := norm_pos_iff.mpr hn
  let y₀ : Data L := ‖q‖⁻¹ • q
  have hy : ‖y₀‖ ≤ 1 := by
    rw [show y₀ = ‖q‖⁻¹ • q from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le),
      inv_mul_cancel₀ hq.ne']
  obtain ⟨f,ht,hf⟩ := control_of_cost_lt hC hb hy
  have he := (terminal_pair_iff hL ha).mp ht p q hp
  have hyq : inner ℝ y₀ q = ‖q‖ := by
    rw [show y₀ = ‖q‖⁻¹ • q from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sq, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  rw [hyq] at he
  calc
    _ = ‖inner ℝ f p‖ := by rw [eq_neg_of_add_eq_zero_left he, norm_neg, Real.norm_of_nonneg hq.le]
    _ ≤ ‖f‖ * ‖p‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hf.le (norm_nonneg _)

theorem observed_iff (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hC : 0 ≤ C) :
    cost L a c h T ≤ ENNReal.ofReal C ↔
      ∀ p q, modalPairs L a c h T p q → ‖q‖ ≤ C * ‖p‖ := by
  constructor
  · intro hb p q hp
    have hl : Tendsto (fun r => r * ‖p‖) (𝓝[>] C) (𝓝 (C * ‖p‖)) :=
      (continuous_id.mul continuous_const).continuousWithinAt
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : C < r)
    have hr' := hC.trans_lt hr
    exact observed_of_cost_lt hL ha hr'
      (hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr').mpr hr)) hp
  · intro hb
    refine cost_le_of_controls hC fun y₀ => ?_
    obtain ⟨ℓ, hℓ, he⟩ := (modal_linear L a c h T).extend hC hb y₀
    obtain ⟨f,hf,hp⟩ := represent ℓ
    refine ⟨f, hf.trans_le hℓ, (terminal_pair_iff hL ha).mpr ?_⟩
    intro p q hq
    rw [hp]
    exact he p q hq

/-- Exact squared form of (2.4), without division by a possibly zero output. -/
theorem cost_le_iff (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hC : 0 ≤ C) :
    cost L a c h T ≤ ENNReal.ofReal C ↔
      ∀ u : Modes L a c h, (∫ x, u.state T x ^ 2 ∂dx L) ≤ C^2 * (∫ t, u.out t ^ 2 ∂dx T) := by
  rw [observed_iff hL ha hC]
  constructor
  · intro hb u
    obtain ⟨p, q, hp, hq⟩ := u.realize hL ha T
    rw [← norm_square q hq, ← u.norm_out hp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb p q ⟨u, hp, hq⟩) _
  · rintro hb p q ⟨u,hp,hq⟩
    apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
    rw [mul_pow, norm_square q hq, u.norm_out hp]
    exact hb u

namespace Modes

variable (u : Modes L a c h)

def advance (s : ℝ) : Modes L a c h where
  n := u.n
  E := u.E
  φ := fun j x => Real.exp (-u.E j*s/h) * u.φ j x
  mode := fun j => mode_scale (u.mode j) _

private theorem time_factor (e h s t : ℝ) :
    Real.exp (-e*t/h) * Real.exp (-e*s/h) = Real.exp (-e*(s+t)/h) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem state_advance (s t x : ℝ) : (u.advance s).state t x = u.state (s+t) x := by
  simp only [state, adjoint, advance, ← mul_assoc, time_factor]
  rfl

theorem out_advance (s t : ℝ) : (u.advance s).out t = u.out (s+t) := by
  simp only [out, flux, advance, derivWithin_const_mul_field, ← mul_assoc, time_factor]
  rfl

theorem out_energy (T : ℝ) : Integrable (fun t => u.out t^2) (dx T) :=
  integrable_dx (u.out_cont.pow 2).continuousOn

theorem state_energy (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (T : ℝ) :
    Integrable (fun x => u.state T x^2) (dx L) :=
  integrable_dx ((u.state_cont hL ha T).pow 2)

theorem loss_advance {s : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) :
    (∫ t, (u.advance s).out t^2 ∂dx T) ≤ (∫ t, u.out t^2 ∂dx (s+T)) := by
  simp_rw [out_advance]
  rw [integral_dx hT, integral_dx (add_nonneg hs hT),
    intervalIntegral.integral_comp_add_left (fun t => u.out t^2), add_zero]
  exact intervalIntegral.integral_mono_interval hs (le_add_of_nonneg_right hT) le_rfl
    (Eventually.of_forall fun _ => sq_nonneg _) ((u.out_cont.pow 2).intervalIntegrable _ _)

end Modes

/-- The optimal cost cannot increase with time. Infinity is allowed throughout. -/
theorem cost_antitone (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    {S : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S) : cost L a c h S ≤ cost L a c h T := by
  obtain ⟨s, hs, rfl⟩ := exists_nonneg_add_of_le hTS
  by_cases ht : cost L a c h T = ⊤
  · rw [ht]
    exact le_top
  let C := (cost L a c h T).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal C = cost L a c h T := ENNReal.ofReal_toReal ht
  rw [add_comm T s, ← he, cost_le_iff hL ha hC]
  intro u
  have hb := (cost_le_iff hL ha hC).mp he.ge (u.advance s)
  simp_rw [Modes.state_advance] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (u.loss_advance hs hT) (sq_nonneg _))

end BoundaryControl.Proof
