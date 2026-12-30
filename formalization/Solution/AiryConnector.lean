module

public import Solution.AiryRotation

/-! The closing segments cost a vanishing error at large radius. The rotated legs converge as a difference. -/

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

namespace Rotate


theorem cubic_real (z : ℂ) : (z^3/4).re = z.re*(z.re^2-3*z.im^2)/4 := by
  rw [show z^3/4 = z^3/↑(4:ℝ) by norm_num,Complex.div_ofReal_re]
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
  ring

theorem exponential_decay (hR : 8 ≤ R) (hl : R/2 ≤ z.re) (hr : z.re ≤ R+1)
    (hi : z.im^2 = R^2) : ‖sample z‖ ≤ Real.exp (-R) := by
  have hp : 0 ≤ z.re := by linarith
  have hn : 1 ≤ ‖1+z‖ := (show 1 ≤ (1+z).re by simp [hp]).trans (re_le_norm _)
  rw [sample,norm_div]
  apply (div_le_self (norm_nonneg _) hn).trans
  rw [airy,Complex.norm_exp,cubic_real,hi,Real.exp_le_exp]
  have he : z.re^2-3*R^2 ≤ -8 := by nlinarith
  linarith only [hl,mul_le_mul_of_nonneg_left he hp]

theorem link_vanish (hu : Direction u) : Tendsto (connector u) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  rw [zero_add] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop (8:ℝ)] with R hR
  have hp : 0 ≤ R := by linarith
  have hb (t : ℝ) (ht : t ∈ uIoc (m₀*R) (1+R)) :
      ‖(1:ℂ) * sample (path ((u-1)*R) 1 t)‖ ≤ Real.exp (-R) := by
    rw [uIoc_of_le (length hp)] at ht
    rw [one_mul]
    have hr : (path ((u-1)*R) 1 t).re = t := by simp [path,dir_re hu]
    apply exponential_decay hR
    · rw [hr]
      linarith only [ht.1,mul_le_mul_of_nonneg_right m_bounds.1 hp]
    · rw [hr,add_comm R]; exact ht.2
    simp [path,mul_pow,dir_im hu]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
  rw [abs_of_nonneg (sub_nonneg.mpr (length hp)),pow_one]
  linarith only [mul_nonneg (Real.exp_pos (-R)).le (mul_nonneg m_bounds.2.2.le hp)]

theorem sample_leg (hu : Direction u) :
    Tendsto (fun R => arc 1 u 0 R sample) atTop (𝓝 (leg model (kernel 1) 0 u)) := by
  apply (intervalIntegral_tendsto_integral_Ioi (μ := volume) 0
    (model_int (kernel 1) le_rfl hu) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  apply intervalIntegral.integral_congr
  intro v hv
  rw [id_eq,uIcc_of_le hR] at hv
  rw [beam,lap_kernel zero_lt_one (hu.ray hv.1).re_pos,model,damp]
  simp [route,sample,div_eq_mul_inv]

theorem leg_limit : Tendsto (fun R => rotateLeg (1+I) R - rotateLeg (1-I) R) atTop
    (𝓝 (leg model (kernel 1) 0 (1+I) - leg model (kernel 1) 0 (1-I))) := by
  have ht := ((sample_leg up).sub (link_vanish up)).sub ((sample_leg down).sub (link_vanish down))
  rw [sub_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [rotate up hR,rotate down hR]
  ring

end Rotate

end BoundaryControl.Proof.Critical
