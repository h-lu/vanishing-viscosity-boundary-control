module

public import Solution.RayLoss
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A Volterra expansion with complex parameter. The pair consists of the value and the scaled spatial derivative. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Volterra

variable {L h R : ℝ}

abbrev Curve (L : ℝ) := C(Icc (0:ℝ) L, ℂ)
abbrev State (L : ℝ) := Curve L × Curve L

variable (hL : 0 < L)

def extc (f : Curve L) : ℝ → ℂ := IccExtend hL.le f

theorem extc_cont (f : Curve L) : Continuous (extc hL f) :=
  continuous_IccExtend_iff.mpr f.continuous

theorem extc_eq (f : Curve L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    extc hL f x = f ⟨x,hx⟩ := by
  change f (projIcc 0 L hL.le x) = _
  rw [projIcc_of_mem hL.le hx]

def K₀ : Curve L →ₗ[ℂ] Curve L where
  toFun f := ⟨fun x => ∫ t in (0:ℝ)..x.val, extc hL f t,
    (intervalIntegral.continuous_primitive (μ := volume) (extc_cont hL f).intervalIntegrable 0).comp continuous_subtype_val⟩
  map_add' f g := by
    ext x : 1
    exact intervalIntegral.integral_add ((extc_cont hL f).intervalIntegrable 0 x.val)
      ((extc_cont hL g).intervalIntegrable 0 x.val)
  map_smul' z f := by
    ext x : 1
    exact intervalIntegral.integral_smul z (extc hL f)

def K : Curve L →L[ℂ] Curve L := (K₀ hL).mkContinuous L fun f => by
  apply ((K₀ hL f).norm_le (mul_nonneg hL.le (norm_nonneg _))).mpr
  intro x
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := extc hL f)
    (a := 0) (b := x.val) (C := ‖f‖) (fun t _ => f.norm_coe_le_norm _)).trans ?_
  rw [sub_zero,abs_of_nonneg x.property.1,mul_comm]
  gcongr
  exact x.property.2

theorem K_apply (f : Curve L) (x : Icc (0:ℝ) L) :
    K hL f x = ∫ t in (0:ℝ)..x.val, extc hL f t := rfl

theorem K_deriv (f : Curve L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (extc hL (K hL f)) (extc hL f x) (Icc 0 L) x := by
  have hc := extc_cont hL f
  have hq (t : ℝ) (ht : t ∈ Icc 0 L) : extc hL (K hL f) t =
      ∫ s in (0:ℝ)..t, extc hL f s := by rw [extc_eq hL _ ht]; rfl
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasDerivWithinAt.congr hq
      (hq _ hx)

def maj (N t : ℝ) (n : ℕ) := (N*t)^n / n.factorial

private theorem maj_int (N x : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..x, N * maj N t n) = maj N x (n+1) := by
  simp only [maj,mul_pow,intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [pow_succ, div_eq_mul_inv _ (((n:ℝ)+1)*_),mul_inv_rev]
  ring

theorem K_bound {N : ℝ} {n : ℕ} {f : Curve L}
    (hb : ∀ t : Icc (0:ℝ) L, ‖f t‖ ≤ N * maj N t n) (x : Icc (0:ℝ) L) :
    ‖K hL f x‖ ≤ maj N x (n+1) := by
  rw [K_apply,← maj_int]
  apply intervalIntegral.norm_integral_le_of_norm_le x.property.1
  · filter_upwards with t ht
    have h : t ∈ Icc 0 L := ⟨ht.1.le,ht.2.trans x.property.2⟩
    rw [extc_eq hL f h]
    exact hb _
  · exact (show Continuous (fun t => N * maj N t n) by unfold maj; fun_prop).intervalIntegrable _ _

end BoundaryControl.Proof.Spectrum.Volterra
