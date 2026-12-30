module

public import Solution.AiryMajorant

/-! Strict contraction at zero time offset by an explicit integral. The half-line energy ratio is at most three quarters. -/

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


theorem Regular.ray_meas (hF : Regular F) (g : HalfLine.Space) (X : ℝ) (u : ℂ) :
    AEStronglyMeasurable (beam F g X u) HalfLine.measure :=
  ((hF.beam_meas g u).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem model_le (hX : 0 ≤ X) (hz : Ray 1 v z) :
    ‖model X z‖ ≤ Real.exp (-X) * roof v := by
  rw [model,norm_mul,damp_norm,mul_comm]
  have hp := (norm_nonneg _).trans (airy_le hz)
  exact mul_le_mul (Real.exp_le_exp.mpr (by rw [hz.re]; nlinarith [hz.hy]))
    (airy_le hz) (norm_nonneg _) (Real.exp_pos _).le

theorem beam_model (g : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    ∀ᵐ v ∂HalfLine.measure, ‖beam model g X u v‖ ≤ Real.exp (-X)*‖g‖ * roof v := by
  filter_upwards [pos_ae] with v hv
  apply (beam_bound model g X hu hv.le).trans
  rw [mul_right_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (model_le hX (hu.ray hv.le)) (norm_nonneg _)

theorem model_int (g : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    Integrable (beam model g X u) HalfLine.measure :=
  (roof_int.const_mul _).mono' (regular_model.ray_meas _ _ _) (beam_model g hX hu)

theorem model_leg (g : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    ‖leg model g X u‖ ≤ Real.exp (-X)*‖g‖*(7/2) := by
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (model_int g hX hu).norm (roof_int.const_mul _)
    (beam_model g hX hu)).trans_eq
  rw [integral_const_mul,roof_total]

theorem model_norm (g : HalfLine.Space) (hX : 0 ≤ X) :
    ‖readout model g X‖ ≤ (7/6) * ‖g‖ * Real.exp (-X) := by
  rw [readout,norm_div,residue_norm]
  apply (div_le_div_of_nonneg_right (norm_sub_le_of_le (model_leg g hX up) (model_leg g hX down))
      (by positivity : (0:ℝ) ≤ 2*Real.pi)).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le
    (show 0 ≤ ‖g‖*Real.exp (-X) by positivity)]

theorem square_model (g : HalfLine.Space) :
    ∀ᵐ X ∂HalfLine.measure, ‖‖readout model g X‖^2‖ ≤
      (7/6*‖g‖)^2 * Real.exp (-2*X) := by
  filter_upwards [pos_ae] with X hX
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (model_norm g hX.le) 2).trans_eq
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  ring_nf

theorem model_power_int (g : HalfLine.Space) :
    Integrable (fun X => ‖readout model g X‖^2) HalfLine.measure :=
  ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0).const_mul _).mono'
    ((regular_model.output_meas g).norm.pow_const 2).aestronglyMeasurable (square_model g)

theorem contraction (g : HalfLine.Space) : power model g ≤ 3/4*‖g‖^2 := by
  have he := square_model g
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at he
  apply (integral_mono_ae (model_power_int g)
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0).const_mul _) he).trans
  have ht : (∫ a, Real.exp (-2*a) ∂HalfLine.measure) = -Real.exp (-2*0)/(-2) :=
    integral_exp_mul_Ioi (by norm_num) 0
  rw [integral_const_mul,ht,
    mul_zero,Real.exp_zero]
  linarith [sq_nonneg ‖g‖]

end BoundaryControl.Proof.Critical
