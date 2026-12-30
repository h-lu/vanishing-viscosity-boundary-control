module

public import Solution.Drift
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.FieldSimp

/-! The signed primitive and the exact conjugated mode. The drift is only smooth on the specified closed interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L h E : ℝ} {a c φ : ℝ → ℝ}

theorem memLp_dx {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) :
    MemLp f 2 (dx L) :=
  (memLp_two_iff_integrable_sq (integrable_dx hf).aestronglyMeasurable).mpr
    (integrable_dx (hf.pow 2))

theorem reversal (T : ℝ) :
    MeasurePreserving (fun t : ℝ => T - t) (dx T) (dx T) := by
  have eq : (fun t : ℝ => T - t) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext t
    simp only [mem_preimage, mem_Ioo, sub_pos, sub_lt_self_iff, and_comm]
  have g := (volume.measurePreserving_sub_left T).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  rw [eq] at g
  exact g

theorem reverse_integral (T : ℝ) (f : ℝ → ℝ) :
    (∫ t, f (T-t) ∂dx T) = ∫ t, f t ∂dx T :=
  (reversal T).integral_comp (MeasurableEquiv.subLeft T).measurableEmbedding f

theorem F_deriv (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (F a) (a x / 2) (Icc 0 L) x := by
  let w := IccExtend hL.le (fun x => a x)
  have hw : Continuous w := continuous_IccExtend_iff.mpr ha.domRestrict
  have he (u : ℝ) (hu : u ∈ Icc 0 L) : F a u = (∫ x in (0 : ℝ)..u, w x) / 2 := by
    unfold F
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun t ht => (IccExtend_of_mem hL.le (fun x => a x)
      (Icc_subset_Icc le_rfl hu.2 ht)).symm
  have hd := (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 x)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).div_const 2
  rw [show w x = a x from IccExtend_of_mem hL.le _ hx] at hd
  exact hd.hasDerivWithinAt.congr he (he x hx)

theorem F_smooth (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) :
    ContDiffOn ℝ ∞ (F a) (Icc 0 L) := by
  rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hL)]
  exact ⟨fun _ hx => (F_deriv hL ha.continuousOn hx).differentiableWithinAt,
    (ha.div_const 2).congr fun x hx =>
      (F_deriv hL ha.continuousOn hx).derivWithin (uniqueDiffOn_Icc hL x hx)⟩

def gauge (a : ℝ → ℝ) (h x : ℝ) : ℝ := Real.exp (-F a x / h)

def modeState (a : ℝ → ℝ) (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := gauge a h x * φ x

theorem gauge_smooth (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (h : ℝ) :
    ContDiffOn ℝ ∞ (gauge a h) (Icc 0 L) := ((F_smooth hL ha).neg.div_const h).exp

theorem state_smooth (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hm : Mode L a c h E φ) : ContDiffOn ℝ 2 (modeState a h φ) (Icc 0 L) :=
  ((gauge_smooth hL ha h).of_le (by simp)).mul hm.1

theorem state_left (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hm : Mode L a c h E φ) :
    derivWithin (modeState a h φ) (Icc 0 L) 0 = derivWithin φ (Icc 0 L) 0 := by
  have hl := left_mem_Icc.mpr hL.le
  have hg := ((gauge_smooth hL ha h).differentiableOn (by simp) 0 hl).hasDerivWithinAt
  have hp := (hm.1.differentiableOn (by decide) 0 hl).hasDerivWithinAt
  have hd := (hg.mul hp).derivWithin (uniqueDiffOn_Icc hL 0 hl)
  simpa [modeState, gauge, F, hm.2.1] using! hd

private theorem gauge_deriv (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (gauge a h) (gauge a h x * (-(a x / 2) / h)) x :=
  (((F_deriv hL ha (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).neg.div_const h).exp

private theorem state_deriv (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hm : Mode L a c h E φ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (modeState a h φ)
      (gauge a h x * (-(a x / 2) / h) * φ x + gauge a h x * deriv φ x) x :=
  (gauge_deriv hL ha hx).mul
    ((hm.1.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by decide)).hasDerivAt

/-- Equation (2.1) implies the exact spatial adjoint equation, for every real E. -/
theorem state_equation (hL : 0 < L) (hh : 0 < h) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hm : Mode L a c h E φ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    h * deriv (deriv (modeState a h φ)) x +
      deriv (fun r => a r * modeState a h φ r) x - c x * modeState a h φ x =
      (-E / h) * modeState a h φ x := by
  have hx' := Icc_mem_nhds hx.1 hx.2
  have ha' := ((ha.contDiffAt hx').differentiableAt (by simp)).hasDerivAt
  have hp := hm.1.contDiffAt hx'
  have hp' := (hp.differentiableAt (by decide)).hasDerivAt
  have hp'' := ((hp.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have hg := gauge_deriv (h := h) hL ha.continuousOn hx
  have hgs := state_deriv hL ha.continuousOn hm hx
  have h2 := (((hg.mul ((ha'.div_const 2).neg.div_const h)).mul hp').add (hg.mul hp''))
  have he : deriv (modeState a h φ) =ᶠ[𝓝 x]
      (fun y => gauge a h y * (-(a y / 2) / h) * φ y + gauge a h y * deriv φ y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (state_deriv hL ha.continuousOn hm hy).deriv
  have heq := hm.2.2.2 x hx
  rw [V, p, div_pow, sq_abs] at heq
  rw [(h2.congr_of_eventuallyEq he).deriv,
    show (fun r => a r * modeState a h φ r) = a * modeState a h φ from rfl, (ha'.mul hgs).deriv]
  simp only [Pi.mul_apply, Pi.neg_apply]
  unfold modeState
  have hi : E * φ x = -h^2 * deriv (deriv φ) x +
      (a x ^ 2 / 2^2 + h * (c x - deriv a x / 2)) * φ x := heq.symm
  calc
    _ = (-gauge a h x / h) * (-h^2 * deriv (deriv φ) x +
        (a x ^ 2 / 2^2 + h * (c x - deriv a x / 2)) * φ x) := by
      field_simp
      ring
    _ = _ := by rw [← hi]; ring

end BoundaryControl.Proof
