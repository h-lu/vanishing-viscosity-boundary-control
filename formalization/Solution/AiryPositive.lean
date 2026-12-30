module

public import Solution.AiryNonzero

/-! Nonvanishing in actual half-line energy follows from the endpoint test by right continuity. -/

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


theorem leg_cont_right (g : HalfLine.Space) (hu : Direction u) :
    Tendsto (fun X => leg model g X u) (𝓝[>] (0:ℝ)) (𝓝 (leg model g 0 u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖g‖ * roof v)
    (Eventually.of_forall fun X => regular_model.ray_meas g X u) _
    (roof_int.const_mul _)
  · filter_upwards with v
    exact (show Continuous (fun X => beam model g X u v) by
      unfold beam model damp; fun_prop).continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
  filter_upwards [beam_model g hX.le hu,pos_ae] with v hv hv'
  refine hv.trans (mul_le_mul_of_nonneg_right ?_
    ((norm_nonneg _).trans (airy_le (hu.ray hv'.le))))
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

theorem power_nonneg (F : ℝ → ℂ → ℂ) (g : HalfLine.Space) : 0 ≤ power F g :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem model_positive : 0 < power model (kernel 1) := by
  have ht : Tendsto (readout model (kernel 1)) (𝓝[>] (0:ℝ))
      (𝓝 (readout model (kernel 1) 0)) :=
    ((leg_cont_right _ up).sub (leg_cont_right _ down)).div_const _
  obtain ⟨t,ht,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually_ne Rotate.test_ne)
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun _ => sq_nonneg _)) (model_power_int _)).mpr
  have he : 0 < HalfLine.measure (Ioo 0 t) := by
    rw [HalfLine.measure,Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self,Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr ht
  exact he.trans_le (measure_mono (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hb hx))))

end BoundaryControl.Proof.Critical
