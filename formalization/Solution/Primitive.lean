module

public import Solution.Extension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! One-dimensional primitives on the original L² space. All estimates are in unweighted Lebesgue measure. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Dirichlet


variable {L : ℝ} {x : ℝ} {f g : ℝ → ℝ}

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, f t

theorem prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := intervalIntegral.integral_same

theorem prim_eq (hx : 0 ≤ x) (f : ℝ → ℝ) : prim f x = ∫ t, f t ∂dx x :=
  (integral_dx hx).symm

theorem prim_congr (hx : x ∈ Icc 0 L) (he : f =ᵐ[dx L] g) : prim f x = prim g x := by
  rw [prim_eq hx.1, prim_eq hx.1]
  exact integral_congr_ae ((ae_mono (dx_mono hx.2)) he)

theorem prim_add (hx : x ∈ Icc 0 L) (hf : Integrable f (dx L)) (hg : Integrable g (dx L)) :
    prim (f+g) x = prim f x + prim g x := by
  simp only [prim_eq hx.1, Pi.add_apply]
  exact integral_add (hf.mono_measure (dx_mono hx.2)) (hg.mono_measure (dx_mono hx.2))

theorem prim_mul (hx : 0 ≤ x) (s : ℝ) (f : ℝ → ℝ) :
    prim (s • f) x = s * prim f x := by
  simp only [prim_eq hx, Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem prim_ac (hL : 0 < L) (hf : Integrable f (dx L)) :
    AbsolutelyContinuousOnInterval (prim f) 0 L :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr hf).absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem prim_cont (hL : 0 < L) (hf : Integrable f (dx L)) :
    ContinuousOn (prim f) (Icc 0 L) := by
  simpa only [uIcc_of_le hL.le] using (prim_ac hL hf).continuousOn

theorem prim_ae (hL : 0 < L) (hf : Integrable f (dx L)) :
    ∀ᵐ x ∂dx L, HasDerivAt (prim f) (f x) x := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr hf
  have h := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hL.le] at h
  filter_upwards [ae_restrict_of_ae h, ae_Icc L] with x hx hm
  exact hx hm 0 (left_mem_Icc.mpr hL.le)

theorem prim_deriv (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (prim f) (f x) (Icc 0 L) x := by
  let w := IccExtend hL.le (fun x => f x)
  have hw : Continuous w := continuous_IccExtend_iff.mpr hf.domRestrict
  have he (u : ℝ) (hu : u ∈ Icc 0 L) : prim f u = (∫ t in (0 : ℝ)..u, w t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun t ht => (IccExtend_of_mem hL.le (fun x => f x)
      (Icc_subset_Icc le_rfl hu.2 ht)).symm
  have hd := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 x)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  rw [show w x = f x from IccExtend_of_mem hL.le _ hx] at hd
  exact hd.hasDerivWithinAt.congr he (he x hx)

theorem data_int (u : Data L) : Integrable (fun x => u x) (dx L) :=
  (Lp.memLp u).integrable (by norm_num)

theorem data_l1 (hL : 0 < L) (u : Data L) :
    (∫ t, ‖u t‖ ∂dx L) ≤ ‖u‖ * Real.sqrt L := by
  let w : Data L := (Lp.memLp u).norm.toLp _
  let e : Data L := (memLp_const (1 : ℝ)).toLp _
  have hw : w =ᵐ[dx L] (fun t => ‖u t‖) := (Lp.memLp u).norm.coeFn_toLp
  have he : e =ᵐ[dx L] (fun _ => (1 : ℝ)) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hwn : ‖w‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg u)).mp
    rw [norm_square w hw, norm_square u (EventuallyEq.refl _ _)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hen : ‖e‖ = Real.sqrt L := by
    apply (sq_eq_sq₀ (norm_nonneg e) (Real.sqrt_nonneg L)).mp
    rw [norm_square e he, Real.sq_sqrt hL.le, int_const_dx hL.le, one_pow, mul_one]
  have heq : (∫ t, ‖u t‖ ∂dx L) = inner ℝ e w := by
    rw [pairing e w hw]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht, one_mul]
  rw [heq, mul_comm, ← hen, ← hwn]
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm e w)

theorem prim_bound (hL : 0 < L) (u : Data L) (hx : x ∈ Icc 0 L) :
    |prim u x| ≤ ‖u‖ * Real.sqrt L := by
  rw [prim_eq hx.1, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_measure (dx_mono hx.2) (Eventually.of_forall fun _ => norm_nonneg _)
      (data_int u).norm).trans (data_l1 hL u))

theorem prim_bound_const {C : ℝ} (hf : ContinuousOn f (Icc 0 L))
    (hb : ∀ y ∈ Icc 0 L, |f y| ≤ C) (hx : x ∈ Icc 0 L) : |prim f x| ≤ x*C := by
  rw [prim_eq hx.1, ← Real.norm_eq_abs, ← int_const_dx hx.1]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((integrable_dx hf).mono_measure (dx_mono hx.2)).norm (integrable_const _) ?_)
  filter_upwards [ae_Icc x] with t ht
  exact hb _ (Icc_subset_Icc le_rfl hx.2 ht)

end BoundaryControl.Proof.Dirichlet
