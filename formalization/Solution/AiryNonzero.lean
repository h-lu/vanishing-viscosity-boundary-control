module

public import Solution.AiryConnector

/-! The test input exp(-t) gives a nonzero output at the endpoint. The two rotated imaginary parts have opposite strict signs. -/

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


def point (u : ℂ) (t : ℝ) := path 0 (turn u) t

theorem point_coords (hu : Direction u) (t : ℝ) :
    (point u t).re = m₀*t ∧ (point u t).im = u.im*t := by
  simp [point,path,turn_re hu,turn_im]

theorem m_square : m₀^2 = 1/3 := by rw [m₀,inv_pow,Real.sq_sqrt (by norm_num),one_div]

theorem real_cubic (hu : Direction u) (t : ℝ) :
    ((point u t)^3/4).im = 0 := by
  let z := point u t
  have he : 3*z.re^2 = z.im^2 := by
    unfold z
    rw [(point_coords hu t).1,(point_coords hu t).2,mul_pow,m_square,mul_pow,dir_im hu]
    ring
  change (z^3/4).im = 0
  rw [show z^3/4 = z^3/↑(4:ℝ) by norm_num,div_ofReal_im]
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
  linear_combination z.im/4 * he

theorem point_ne (hu : Direction u) (ht : 0 ≤ t) : 1 + point u t ≠ 0 := by
  intro hn
  have he := congrArg re hn
  rw [add_re,one_re,zero_re,(point_coords hu t).1] at he
  linarith [mul_nonneg m_bounds.2.2.le ht]

def ordinate (u : ℂ) (t : ℝ) := (turn u * sample (point u t)).im

theorem ordinate_eq (hu : Direction u) (t : ℝ) :
    ordinate u t =
      (u.im/normSq (1+point u t))*Real.exp ((point u t)^3/4).re := by
  have he : (point u t)^3/4 = (↑((point u t)^3/4).re:ℂ) :=
    Complex.ext rfl (real_cubic hu t)
  have hi : (turn u/(1+point u t)).im = u.im/normSq (1+point u t) := by
    rw [div_im,← sub_div,turn_re hu,turn_im,add_re,add_im,one_re,one_im,
      (point_coords hu t).1,(point_coords hu t).2]
    ring
  rw [ordinate,sample,show turn u * (airy (point u t)/(1+point u t)) =
    turn u/(1+point u t)*airy (point u t) by ring,mul_im,hi,airy,he,
    exp_ofReal_im,exp_ofReal_re,mul_zero,zero_add,ofReal_re]

theorem reach_cont (hu : Direction u) (R : ℝ) :
    ContinuousOn (fun t => turn u * sample (point u t)) (Icc 0 R) := by
  have hp : Continuous (point u) := path_cont _ _
  have hc : Continuous airy := by unfold airy; fun_prop
  exact continuousOn_const.mul ((hc.comp hp).continuousOn.div
    (continuousOn_const.add hp.continuousOn) fun _ ht => point_ne hu ht.1)

theorem ordinate_int (hu : Direction u) (hR : 0 ≤ R) :
    (rotateLeg u R).im = ∫ t in (0:ℝ)..R, ordinate u t := by
  exact (imCLM.intervalIntegral_comp_comm ((reach_cont hu R).intervalIntegrable_of_Icc hR)).symm

theorem above (ht : 0 ≤ t) : 0 < ordinate (1+I) t := by
  have h := normSq_pos.mpr (point_ne up ht)
  rw [ordinate_eq up,add_im,one_im,I_im,zero_add]
  positivity

theorem below (ht : 0 ≤ t) : ordinate (1-I) t < 0 := by
  have h := normSq_pos.mpr (point_ne down ht)
  rw [ordinate_eq down,sub_im,one_im,I_im,zero_sub]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) h) (Real.exp_pos _)

theorem ordinate_cont (hu : Direction u) (R : ℝ) :
    ContinuousOn (ordinate u) (Icc 0 R) := continuous_im.comp_continuousOn (reach_cont hu R)

theorem test_pos : 0 < (leg model (kernel 1) 0 (1+I) - leg model (kernel 1) 0 (1-I)).im := by
  have hp := intervalIntegral.integral_pos zero_lt_one (ordinate_cont up 1)
    (fun x hx => (above hx.1.le).le) ⟨0,left_mem_Icc.mpr zero_le_one,above le_rfl⟩
  apply hp.trans_le
  apply ge_of_tendsto (continuous_im.tendsto _ |>.comp leg_limit)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hr := zero_le_one.trans hR
  rw [Function.comp_apply,sub_im,ordinate_int up hr,ordinate_int down hr]
  have hm := intervalIntegral.integral_mono_interval (μ := volume) le_rfl zero_le_one hR
    (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun _ ht => (above ht.1.le).le)
    ((ordinate_cont up R).intervalIntegrable_of_Icc hr)
  rw [sub_eq_add_neg,← intervalIntegral.integral_neg]
  exact hm.trans (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hr (fun t ht => neg_nonneg.mpr (below ht.1).le)))

theorem test_ne : readout model (kernel 1) 0 ≠ 0 :=
  div_ne_zero (fun e => test_pos.ne' (congrArg im e))
    (norm_pos_iff.mp (by rw [residue_norm]; positivity))

end Rotate

end BoundaryControl.Proof.Critical
