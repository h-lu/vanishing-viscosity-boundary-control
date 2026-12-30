module

public import Solution.AiryPositive

/-! Half-line integrability and energy bounds for any measurable kernel with an exponential envelope. -/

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


theorem exp_int (hr : 0 < r) :
    Integrable (fun X : ℝ => Real.exp (-r*X)) HalfLine.measure :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0

theorem decrease (hr : 0 < r) (hx : 0 ≤ X) : Real.exp (-r*X) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hx)

theorem unit_int : Integrable (fun v => Real.exp (-v)) HalfLine.measure := by
  simpa using exp_int one_pos

theorem unit_total : (∫ v, Real.exp (-v) ∂HalfLine.measure) = 1 := by
  simp only [HalfLine.measure]
  simpa using integral_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0

structure Envelope (F : ℝ → ℂ → ℂ) (C r : ℝ) : Prop where
  hC : 0 < C
  hr : 0 < r
  reg : Regular F
  dom : Dominated F C r

namespace Envelope
variable (H : Envelope F C r)
include H

theorem along_bound (g : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    ∀ᵐ v ∂HalfLine.measure, ‖beam F g X u v‖ ≤ C * Real.exp (-r*X)*‖g‖ * Real.exp (-v) := by
  filter_upwards [pos_ae] with v hv
  apply (beam_bound F g X hu hv.le).trans
  rw [mul_right_comm _ ‖g‖]
  exact mul_le_mul_of_nonneg_right (H.dom hX (hu.ray hv.le)) (norm_nonneg _)

theorem beam_int (g : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    Integrable (beam F g X u) HalfLine.measure :=
  (unit_int.const_mul _).mono' (H.reg.ray_meas _ _ _) (H.along_bound g hX hu)

theorem leg_bound (g : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    ‖leg F g X u‖ ≤ C * Real.exp (-r*X)*‖g‖ := by
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (H.beam_int g hX hu).norm (unit_int.const_mul _)
    (H.along_bound g hX hu)).trans_eq
  rw [integral_const_mul,unit_total,mul_one]

theorem output_bound (g : HalfLine.Space) (hX : 0 ≤ X) :
    ‖readout F g X‖ ≤ C * Real.exp (-r*X)*‖g‖ := by
  rw [readout,norm_div,residue_norm]
  apply (div_le_div_of_nonneg_right (norm_sub_le_of_le (H.leg_bound g hX up)
      (H.leg_bound g hX down)) (by positivity : (0:ℝ) ≤ 2*Real.pi)).trans
  rw [div_le_iff₀ (by positivity)]
  have := H.hC
  linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    (show 0 ≤ C*Real.exp (-r*X)*‖g‖ by positivity)]

theorem output_constant (g : HalfLine.Space) (hX : 0 ≤ X) :
    ‖readout F g X‖ ≤ C*‖g‖ :=
  (H.output_bound g hX).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right H.hC.le (decrease H.hr hX)) (norm_nonneg _))

theorem power_int (g : HalfLine.Space) :
    Integrable (fun X => ‖readout F g X‖^2) HalfLine.measure := by
  refine ((exp_int H.hr).const_mul ((C*‖g‖)^2)).mono'
    ((H.reg.output_meas g).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [pos_ae] with X hX
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact (mul_le_mul (H.output_constant g hX.le) (H.output_bound g hX.le) (norm_nonneg _)
    (mul_nonneg H.hC.le (norm_nonneg _))).trans_eq (by ring)

end Envelope

end BoundaryControl.Proof.Critical
