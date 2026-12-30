module

public import Solution.ProjectionLimit

/-! Continuity of the limiting energy in the genuine half-line Hilbert space. -/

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


theorem lap_diff (g j : HalfLine.Space) (hz : 0 < z.re) :
    lap (g-j) z = lap g z-lap j z := by
  rw [lap,lap,lap,← integral_sub (lap_integrable g hz) (lap_integrable j hz)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub g j] with t ht
  rw [ht,Pi.sub_apply,Complex.ofReal_sub,sub_mul]

theorem leg_diff (g j : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    leg model (g-j) X u = leg model g X u - leg model j X u := by
  rw [leg,leg,leg,← integral_sub (model_int g hX hu) (model_int j hX hu)]
  apply integral_congr_ae
  filter_upwards [pos_ae] with t ht
  rw [beam,lap_diff _ _ (hu.ray ht.le).re_pos,beam,beam,mul_sub,mul_sub]

theorem output_diff (g j : HalfLine.Space) (hX : 0 ≤ X) :
    readout model (g-j) X = readout model g X-readout model j X := by
  rw [readout,readout,readout,leg_diff g j hX up,leg_diff g j hX down,sub_sub_sub_comm,sub_div]

theorem output_constant (g : HalfLine.Space) (hX : 0 ≤ X) :
    ‖readout model g X‖ ≤ 7/6*‖g‖ :=
  (model_norm g hX).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hX)))

theorem model_diff (g j : HalfLine.Space) :
    |power model g-power model j| ≤ (7/6*‖g‖+7/6*‖j‖)*(7/6*‖g-j‖) := by
  rw [power,power,← integral_sub (model_power_int g) (model_power_int j)]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (show (∫ X, (7/6*‖g‖+7/6*‖j‖)*(7/6*‖g-j‖)*Real.exp (-X)
    ∂HalfLine.measure) ≤ _ from le_of_eq (by rw [integral_const_mul,unit_total,mul_one]))
  apply integral_mono_ae ((model_power_int g).sub (model_power_int j)).abs (unit_int.const_mul _)
  filter_upwards [pos_ae] with X hx
  rw [Pi.sub_apply,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_assoc]
  have ht := model_norm (g-j) hx.le
  rw [output_diff g j hx.le] at ht
  exact mul_le_mul (add_le_add (output_constant g hx.le) (output_constant j hx.le))
    ((abs_norm_sub_norm_le _ _).trans ht) (abs_nonneg _) (by positivity)

theorem model_cont : Continuous (power model) := by
  rw [continuous_iff_continuousAt]
  intro g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Continuous (fun j : HalfLine.Space =>
      (7/6*‖j‖+7/6*‖g‖)*(7/6*‖j-g‖)) := by fun_prop
  have ht := hu.tendsto g
  simp only [sub_self,norm_zero,mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
    rw [Real.norm_eq_abs]
    exact model_diff j g) ht

end BoundaryControl.Proof.Critical
