module

public import Solution.KernelRegular

/-! A quantitative integrable bound on the limiting cubic contour, without using a special-function library. -/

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


def roof (v : ℝ) := if v ≤ 3/2 then 2 else Real.exp (-2*(v-3/2))

theorem airy_norm (hz : Ray 1 v z) :
    ‖airy z‖ = Real.exp ((1+3*v-2*v^3)/4) := by
  rw [airy,Complex.norm_exp,show z^3/4 = z^3/↑(4:ℝ) by norm_num,Complex.div_ofReal_re]
  have hi : z.im^2 = v^2 := by rw [← sq_abs,hz.im]
  simp only [pow_succ, pow_zero,one_mul,Complex.mul_re,Complex.mul_im,hz.re]
  congr 2
  linear_combination -3*(1+v)*hi

theorem airy_le (hz : Ray 1 v z) : ‖airy z‖ ≤ roof v := by
  rw [airy_norm hz,roof]
  split_ifs with h
  · have ha : (1+3*v-2*v^3)/4 ≤ 5/8 := by
      linarith only [h,mul_nonneg (show 0 ≤ 2*v+14/5 by linarith [hz.hy]) (sq_nonneg (v-7/10))]
    exact (Real.exp_le_exp.mpr (ha.trans (by linarith [Real.log_two_gt_d9] :
      (5:ℝ)/8 ≤ Real.log 2))).trans_eq (Real.exp_log (by norm_num))
  rw [Real.exp_le_exp]
  linarith only [h,mul_nonneg (show 0 ≤ 2*v+6 by linarith [hz.hy]) (sq_nonneg (v-3/2))]

theorem roof_head : EqOn roof (fun _ => 2) (Ioc 0 (3/2)) :=
  fun _ hv => ite_eq_left hv.2

theorem roof_tail : EqOn roof (fun v => Real.exp 3 * Real.exp (-2*v)) (Ioi (3/2)) := by
  intro v hv
  dsimp only
  rw [roof,ite_eq_right (not_le.mpr hv),← Real.exp_add]
  ring_nf

theorem roof_parts :
    IntegrableOn roof (Ioc 0 (3/2)) ∧ IntegrableOn roof (Ioi (3/2)) := by
  exact ⟨(integrableOn_const (by simp : volume (Ioc (0:ℝ) (3/2)) ≠ ⊤)).congr_fun
    roof_head.symm measurableSet_Ioc,
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) (3/2)).const_mul (Real.exp 3))
      roof_tail.symm measurableSet_Ioi⟩

theorem roof_int : Integrable roof HalfLine.measure := by
  have h := roof_parts.1.union roof_parts.2
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 3/2)] at h
  exact h

theorem roof_total : (∫ v, roof v ∂HalfLine.measure) = 7/2 := by
  have hd : Disjoint (Ioc (0:ℝ) (3/2)) (Ioi (3/2)) :=
    disjoint_left.mpr fun _ hv ht => (not_lt_of_ge hv.2) ht
  rw [HalfLine.measure,← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 3/2),
    setIntegral_union hd measurableSet_Ioi roof_parts.1 roof_parts.2,
    setIntegral_congr_fun measurableSet_Ioc roof_head,
    setIntegral_congr_fun measurableSet_Ioi roof_tail,
    setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
  norm_num
  rw [Real.exp_neg]
  field_simp
  ring

end BoundaryControl.Proof.Critical
