module

public import Solution.BeamIntegrals

/-! The integrated difference of multipliers controls the output error uniformly over inputs. -/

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


def delta (F G : ℝ → ℂ → ℂ) (X : ℝ) (u : ℂ) (v : ℝ) :=
  ‖F X (route u v) - G X (route u v)‖

def discrepancy (F G : ℝ → ℂ → ℂ) (u : ℂ) (X : ℝ) :=
  ∫ v, delta F G X u v ∂HalfLine.measure

variable (H : Envelope F C r) (J : Envelope G C r)
include H J

theorem delta_meas (u : ℂ) : Measurable (fun p : ℝ × ℝ => delta F G p.1 u p.2) := by
  have hp : Measurable (fun p : ℝ × ℝ => (p.1,route u p.2)) :=
    measurable_fst.prodMk ((route_cont u).measurable.comp measurable_snd)
  have h₁ := H.reg
  have h₂ := J.reg
  unfold Regular at h₁ h₂
  exact ((h₁.comp hp).sub (h₂.comp hp)).norm

theorem discrepancy_meas (u : ℂ) : Measurable (discrepancy F G u) :=
  ((delta_meas H J u).stronglyMeasurable.integral_prod_right' (ν := HalfLine.measure)).measurable

theorem delta_bound (hX : 0 ≤ X) (hu : Direction u) :
    ∀ᵐ v ∂HalfLine.measure, ‖delta F G X u v‖ ≤ 2*C*Real.exp (-r*X)*Real.exp (-v) := by
  filter_upwards [pos_ae] with v hv
  rw [delta,Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le_of_le (H.dom hX (hu.ray hv.le)) (J.dom hX (hu.ray hv.le))).trans_eq
    (by ring)

theorem delta_int (hX : 0 ≤ X) (hu : Direction u) :
    Integrable (delta F G X u) HalfLine.measure :=
  (unit_int.const_mul _).mono'
    (((H.reg.along _ _).sub (J.reg.along _ _)).norm.aestronglyMeasurable) (delta_bound H J hX hu)

theorem discrepancy_bound (hu : Direction u) :
    ∀ᵐ X ∂HalfLine.measure, ‖discrepancy F G u X‖ ≤ 2*C*Real.exp (-r*X) := by
  filter_upwards [pos_ae] with X hx
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (delta_int H J hx.le hu).norm (unit_int.const_mul _)
    (delta_bound H J hx.le hu)).trans_eq
  rw [integral_const_mul,unit_total,mul_one]

theorem discrepancy_int (hu : Direction u) :
    Integrable (discrepancy F G u) HalfLine.measure :=
  ((exp_int H.hr).const_mul _).mono'
    (discrepancy_meas H J u).aestronglyMeasurable (discrepancy_bound H J hu)

theorem leg_error (g : HalfLine.Space) (hX : 0 ≤ X) (hu : Direction u) :
    ‖leg F g X u-leg G g X u‖ ≤ discrepancy F G u X * ‖g‖ := by
  rw [leg,leg,← integral_sub (H.beam_int g hX hu) (J.beam_int g hX hu),discrepancy,
    ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((H.beam_int g hX hu).sub' (J.beam_int g hX hu)).norm
    ((delta_int H J hX hu).mul_const _)
  filter_upwards [pos_ae] with v hv
  rw [beam,beam,← mul_sub,← sub_mul]
  exact beam_bound (fun x z => F x z-G x z) g X hu hv.le

theorem output_error (g : HalfLine.Space) (hX : 0 ≤ X) :
    ‖readout F g X-readout G g X‖ ≤
      (discrepancy F G (1+I) X + discrepancy F G (1-I) X)*‖g‖ := by
  rw [readout,readout,← sub_div,sub_sub_sub_comm,norm_div,residue_norm,add_mul]
  exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans
    (norm_sub_le_of_le (leg_error H J g hX up) (leg_error H J g hX down))

end BoundaryControl.Proof.Critical
