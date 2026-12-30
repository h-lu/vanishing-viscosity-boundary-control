module

public import Solution.WeightShift

/-! Affine normalization of the Poisson average against a localized spectral test. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Average

open Spectrum Turning Short Wave
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {J : Patch L a c} {f g : ℝ → ℝ}


def average (η E : ℝ) (f : ℝ → ℝ) := ∫ z, (1+z^2)⁻¹*f (E+η*z)

theorem average_eq (hη : 0 < η) (E : ℝ) (f : ℝ → ℝ) :
    average η E f = ∫ x, poisson η (E-x)*f x := by
  let g x := poisson η (E-x)*f x
  have he := Measure.integral_comp_mul_left (fun y => g (E+y)) η
  rw [integral_add_left_eq_self,smul_eq_mul,abs_of_pos (inv_pos.mpr hη)] at he
  change _ = ∫ x, g x
  rw [← mul_inv_cancel_left₀ hη.ne' (∫ x, g x),← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  dsimp [g,poisson]
  rw [show E-(E+η*z) = -(η*z) by ring,neg_sq,
    show (η*z)^2+η^2 = η^2*(1+z^2) by ring]
  field_simp

theorem average_int (hf : Continuous f) (hk : ∀ x, |f x| ≤ K) (η E : ℝ) :
    Integrable (fun z => (1+z^2)⁻¹*f (E+η*z)) := by
  apply (integrable_inv_one_add_sq.mul_const K).mono'
  · exact ((show Continuous (fun z : ℝ => (1+z^2)⁻¹) by
      fun_prop (disch := intro x; positivity)).mul (hf.comp (by fun_prop))).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < (1+z^2)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left (hk _) (by positivity)

theorem average_cut (hη : 0 < η) (E : ℝ)
    (hf : ∀ x, f x ≠ 0 → x ∈ Icc s t) :
    average η E f = ∫ x in Icc s t, poisson η (E-x)*f x := by
  rw [average_eq hη,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hm : x ∈ Icc s t
  · simp [hm]
  have hz : f x = 0 := not_ne_iff.mp fun h => hm (hf x h)
  simp [hm,hz]

theorem poisson_cont (hη : 0 < η) (E : ℝ) :
    Continuous (fun x => poisson η (E-x)) := by
  unfold poisson
  fun_prop (disch := intro x; positivity)

end BoundaryControl.Proof.Endpoint.Average
