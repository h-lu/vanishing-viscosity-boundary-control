module

public import Solution.Green
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Compactness of the inverse of the Dirichlet Laplacian. The lift to bounded continuous representatives is compact by Arzelà–Ascoli. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Dirichlet


open BoundedContinuousFunction

variable {L : ℝ}

def liftLinear (hL : 0 < L) : Data L →ₗ[ℝ] (Icc (0 : ℝ) L →ᵇ ℝ) where
  toFun f := mkOfCompact ⟨fun x => solution f x, (solution_cont hL f).domRestrict⟩
  map_add' f g := by ext x; exact solution_add hL f g x.property
  map_smul' s f := by ext x; exact solution_mul hL s f x.property

theorem lift_apply (hL : 0 < L) (f : Data L) (x : Icc (0 : ℝ) L) :
    liftLinear hL f x = solution f x := rfl

theorem lift_bound (hL : 0 < L) (f : Data L) :
    ‖liftLinear hL f‖ ≤ 2 * L * Real.sqrt L * ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ 2*L*Real.sqrt L*‖f‖)).mpr
  intro x
  rw [lift_apply, Real.norm_eq_abs]
  exact (solution_bound hL f x.property).trans
    ((mul_le_mul_of_nonneg_right x.property.2
      (by positivity : (0 : ℝ) ≤ 2*(‖f‖*Real.sqrt L))).trans_eq (by ring))

theorem lift_compact (hL : 0 < L) : IsCompactOperator (liftLinear hL) := by
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (liftLinear hL) zero_lt_one]
  apply arzela_ascoli (Metric.closedBall 0 (2*L*Real.sqrt L)) (isCompact_closedBall _ _)
  · rintro _ x ⟨f,hf,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
    exact (norm_coe_le_norm _ _).trans ((lift_bound hL f).trans
      (mul_le_of_le_one_right (by positivity) hf))
  · apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ ⟨2*Real.sqrt L, by positivity⟩
    rintro ⟨_,f,hf,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hbd (s : ℝ) (hs : s ∈ Icc 0 L) : ‖slope f s‖ ≤ 2*Real.sqrt L := by
      rw [Real.norm_eq_abs]
      exact (slope_bound hL f hs).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) hf) (by norm_num))
    have hv := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hs => solution_deriv hL f hs) hbd y.property x.property
    simpa only [dist_eq_norm, Subtype.dist_eq, lift_apply] using! hv

def green (hL : 0 < L) : Data L →L[ℝ] Data L :=
  (BoundedContinuousFunction.toLp 2 (dx L) ℝ).comp
    ((compContinuousCLM ℝ ℝ (⟨projIcc 0 L hL.le, continuous_projIcc⟩ :
      C(ℝ, Icc (0 : ℝ) L))).comp ((liftLinear hL).mkContinuous _ (lift_bound hL)))

theorem green_ae (hL : 0 < L) (f : Data L) : green hL f =ᵐ[dx L] solution f := by
  let P : C(ℝ, Icc (0 : ℝ) L) := ⟨projIcc 0 L hL.le, continuous_projIcc⟩
  refine (BoundedContinuousFunction.coeFn_toLp 2 (dx L) ℝ
    ((liftLinear hL f).compContinuous P)).trans ?_
  filter_upwards [ae_Icc L] with x hx
  change solution f (projIcc 0 L hL.le x) = solution f x
  rw [projIcc_of_mem hL.le hx]

theorem green_compact (hL : 0 < L) : IsCompactOperator (green hL) :=
  ((lift_compact hL).clm_comp (compContinuousCLM ℝ ℝ
    (⟨projIcc 0 L hL.le, continuous_projIcc⟩ : C(ℝ, Icc (0 : ℝ) L)))).clm_comp
      (BoundedContinuousFunction.toLp 2 (dx L) ℝ)

theorem green_inner (hL : 0 < L) (f g : Data L) :
    inner ℝ (green hL f) g = ∫ x, slope f x * slope g x ∂dx L := by
  rw [← energy_identity hL, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [green_ae hL f] with x hx
  rw [Real.inner_apply, hx]

theorem green_symmetric (hL : 0 < L) (f g : Data L) :
    inner ℝ (green hL f) g = inner ℝ f (green hL g) := by
  rw [real_inner_comm _ f, green_inner, green_inner]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem green_nonneg (hL : 0 < L) (f : Data L) : 0 ≤ inner ℝ (green hL f) f := by
  rw [green_inner]
  exact integral_nonneg (fun _ => mul_self_nonneg _)

theorem green_injective (hL : 0 < L) : Function.Injective (green hL) := by
  intro f g he
  apply sub_eq_zero.mp
  apply solution_injective hL
  exact (green_ae hL (f-g)).symm.trans (by
    rw [map_sub, he, sub_self]
    exact Lp.coeFn_zero ℝ 2 (dx L))

end BoundaryControl.Proof.Dirichlet
