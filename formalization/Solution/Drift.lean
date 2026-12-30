module

public import Solution.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Closed interval drift geometry and the extended transit integral. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L : ℝ} {a : ℝ → ℝ}

theorem ae_Ioo (L : ℝ) : ∀ᵐ x ∂dx L, x ∈ Ioo 0 L :=
  ae_restrict_mem measurableSet_Ioo

theorem ae_Icc (L : ℝ) : ∀ᵐ x ∂dx L, x ∈ Icc 0 L :=
  (ae_Ioo L).mono fun _ hx => Ioo_subset_Icc_self hx

instance finite_dx (L : ℝ) : IsFiniteMeasure (dx L) := by
  unfold dx
  infer_instance

theorem integrable_dx {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) :
    Integrable f (dx L) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem integral_dx {f : ℝ → ℝ} (hL : 0 ≤ L) :
    (∫ x, f x ∂dx L) = ∫ x in (0 : ℝ)..L, f x := by
  rw [intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo]
  rfl

theorem cont_p (ha : ContinuousOn a (Icc 0 L)) :
    ContinuousOn (p a) (Icc 0 L) := ha.abs.div_const 2

theorem cont_V (ha : ContinuousOn a (Icc 0 L)) :
    ContinuousOn (V a) (Icc 0 L) := (cont_p ha).pow 2

theorem p_nonneg (a : ℝ → ℝ) (x : ℝ) : 0 ≤ p a x :=
  div_nonneg (abs_nonneg _) (by norm_num)

theorem V_zero_iff (a : ℝ → ℝ) (x : ℝ) : V a x = 0 ↔ a x = 0 := by
  simp [V, p]

theorem m_attained (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) :
    ∃ x ∈ Icc 0 L, V a x = m L a :=
  (isCompact_Icc.image_of_continuousOn (cont_V ha)).sInf_mem
    ((nonempty_Icc.mpr hL.le).image _)

theorem m_le (ha : ContinuousOn a (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    m L a ≤ V a x :=
  csInf_le (isCompact_Icc.image_of_continuousOn (cont_V ha)).bddBelow (mem_image_of_mem _ hx)

theorem m_nonneg (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) : 0 ≤ m L a := by
  obtain ⟨x, _, hx⟩ := m_attained hL ha
  rw [← hx]
  exact sq_nonneg _

theorem m_zero_iff (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) :
    m L a = 0 ↔ ∃ x ∈ Icc 0 L, a x = 0 := by
  constructor
  · intro hm
    obtain ⟨x, h, hx⟩ := m_attained hL ha
    exact ⟨x, h, (V_zero_iff _ _).mp (hx.trans hm)⟩
  · rintro ⟨x, hx, hz⟩
    exact le_antisymm ((m_le ha hx).trans_eq ((V_zero_iff _ _).mpr hz)) (m_nonneg hL ha)

theorem drift_sign (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) :
    0 < m L a ↔ Positive L a ∨ Negative L a := by
  rw [lt_iff_le_and_ne, and_iff_right (m_nonneg hL ha), ne_comm, ne_eq, m_zero_iff hL ha]
  constructor
  · intro hn
    by_cases hp : Positive L a
    · exact .inl hp
    right
    unfold Positive at hp
    push Not at hp
    obtain ⟨x, hx, hd⟩ := hp
    intro y hy
    by_contra! h
    exact hn (isPreconnected_Icc.intermediate_value hx hy ha ⟨hd, h⟩)
  · rintro (hp|hn) ⟨x, hx, he⟩
    · exact (hp x hx).ne' he
    · exact (hn x hx).ne he

theorem ne_zero_of_sign (hs : Positive L a ∨ Negative L a) {x : ℝ} (hx : x ∈ Icc 0 L) :
    a x ≠ 0 := hs.elim (fun h => (h _ hx).ne') fun h => (h _ hx).ne

theorem p_pos (hs : Positive L a ∨ Negative L a) {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 < p a x := half_pos (abs_pos.mpr (ne_zero_of_sign hs hx))

/-- Finite-valued transit time, used only for a drift bounded away from zero. -/
def transit (L : ℝ) (a : ℝ → ℝ) : ℝ := ∫ x, |a x|⁻¹ ∂dx L

theorem transit_pos (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hs : Positive L a ∨ Negative L a) : 0 < transit L a := by
  have hp : ∀ x ∈ Icc (0 : ℝ) L, 0 < |a x| := fun _ hx =>
    abs_pos.mpr (ne_zero_of_sign hs hx)
  rw [transit, integral_dx hL.le]
  exact intervalIntegral.integral_pos hL (ha.abs.inv₀ fun x hx => (hp x hx).ne')
    (fun x hx => (inv_pos.mpr (hp x (Ioc_subset_Icc_self hx))).le)
    ⟨0, left_mem_Icc.mpr hL.le, inv_pos.mpr (hp 0 (left_mem_Icc.mpr hL.le))⟩

theorem tau_of_sign (ha : ContinuousOn a (Icc 0 L)) (hs : Positive L a ∨ Negative L a) :
    tau L a = ENNReal.ofReal (∫ x, (p a x)⁻¹ ∂dx L) := by
  have hi : Integrable (fun x => (p a x)⁻¹) (dx L) := integrable_dx ((cont_p ha).inv₀ fun _ hx => (p_pos hs hx).ne')
  rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_Icc L).mono fun _ hx =>
    (inv_pos.mpr (p_pos hs hx)).le)]
  apply lintegral_congr_ae
  filter_upwards [ae_Icc L] with x hx
  exact (ENNReal.ofReal_inv_of_pos (p_pos hs hx)).symm

theorem tau_eq_twice (ha : ContinuousOn a (Icc 0 L)) (hs : Positive L a ∨ Negative L a) :
    tau L a = ENNReal.ofReal (2 * transit L a) := by
  rw [tau_of_sign ha hs, transit, ← integral_const_mul]
  congr 1
  simp_rw [p, inv_div, div_eq_mul_inv]

theorem tau_half (ha : ContinuousOn a (Icc 0 L)) (hs : Positive L a ∨ Negative L a) :
    tau L a / 2 = ENNReal.ofReal (transit L a) := by
  rw [tau_eq_twice ha hs, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

theorem tau_finite (ha : ContinuousOn a (Icc 0 L)) (hs : Positive L a ∨ Negative L a) :
    tau L a < ⊤ := by rw [tau_of_sign ha hs]; exact ENNReal.ofReal_lt_top

private theorem no_integrable_inverse {b : ℝ} (hb : 0 < b) :
    ¬IntervalIntegrable (fun x : ℝ => |x|⁻¹) volume 0 b := by
  intro hi
  have hi' : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 b) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hi).congr_fun ?_
      measurableSet_Ioo
    intro x hx
    simp only [abs_of_pos hx.1]
  have hn := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ)) hb).mp
    (by simpa only [Real.rpow_neg_one] using hi')
  exact (lt_irrefl _ hn)

private theorem no_integrable_inverse_at {z : ℝ} (hL : 0 < L) (hz : z ∈ Icc 0 L) :
    ¬Integrable (fun x => |x-z|⁻¹) (dx L) := by
  intro hi
  have hii : IntervalIntegrable (fun x => |x-z|⁻¹) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr hi
  rcases lt_or_eq_of_le hz.2 with h|rfl
  · have htr : IntervalIntegrable (fun x : ℝ => |x|⁻¹) volume (0-z) (L-z) := by
      simpa only [add_sub_cancel_right] using hii.comp_add_right z
    apply no_integrable_inverse (sub_pos.mpr h)
    apply htr.mono_set
    rw [uIcc_of_le (sub_nonneg.mpr h.le), uIcc_of_le (by linarith : 0 - z ≤ L - z)]
    exact Icc_subset_Icc (sub_nonpos.mpr hz.1) le_rfl
  · apply no_integrable_inverse hL
    simpa only [sub_sub_cancel_left, sub_self, sub_zero, sub_right_comm, abs_neg,
      sub_sub_cancel, neg_sub] using (hii.comp_sub_left z).symm

/-- Divergence at a drift zero, even when only a one-sided neighborhood is available. -/
theorem tau_top_of_zero (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hm : m L a = 0) : tau L a = ⊤ := by
  obtain ⟨z, hz, he⟩ := (m_zero_iff hL ha.continuousOn).mp hm
  obtain ⟨K, hK⟩ := ha.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  let C : ℝ := K + 1
  have hC : 0 < C := by unfold C; positivity
  have hb (x : ℝ) (hx : x ∈ Icc 0 L) : p a x ≤ C * |x-z| := by
    have hd := hK.dist_le_mul x hx z hz
    rw [he, Real.dist_eq, Real.dist_eq, sub_zero] at hd
    unfold p C
    nlinarith [abs_nonneg (x - z), abs_nonneg (a x)]
  let g : ℝ → ℝ := fun x => (C * |x-z|)⁻¹
  have hg : (∫⁻ x, ENNReal.ofReal (g x) ∂dx L) ≤ tau L a := by
    apply lintegral_mono_ae
    filter_upwards [ae_Icc L] with x hx
    by_cases hxz : x = z
    · simp [g, hxz]
    rw [show g x = _ from rfl, ENNReal.ofReal_inv_of_pos
      (mul_pos hC (abs_pos.mpr (sub_ne_zero.mpr hxz)))]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hb x hx))
  by_contra h
  have hi : Integrable g (dx L) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((show Continuous fun x => C * |x-z| from
        continuous_const.mul (continuous_id.sub continuous_const).abs).measurable.inv.aestronglyMeasurable)
      (Eventually.of_forall fun x => inv_nonneg.mpr (mul_nonneg hC.le (abs_nonneg _)))).mp
      (ne_top_of_le_ne_top h hg)
  apply no_integrable_inverse_at hL hz
  simpa only [g, mul_inv_rev, mul_left_comm C, mul_inv_cancel₀ hC.ne', mul_one]
    using hi.const_mul C

end BoundaryControl.Proof
