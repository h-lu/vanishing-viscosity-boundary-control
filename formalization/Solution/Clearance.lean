module

public import Solution.Supercritical

/-! A uniform time margin for an arbitrary finite family of real exponentials. The application uses frequencies √(E²+ω²). -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


structure Clearance (S : Finset ι) (w : ι → ℝ) (h T d γ : ℝ) : Prop where
  hh : 0 < h
  hT : 0 < T
  hd : 0 < d
  hγ : 0 < γ
  scale : h ≤ d
  high : ∀ i, d < w i
  inj : Function.Injective w
  bound : h * ∑ i ∈ S, 2 / (w i-d) ≤ T-γ

theorem ray_cost (r : Ray d y z) (he : d < E) : gain E z ≤ (d+y)*(2/(E-d)) := by
  have hd := r.hd
  have hy := r.hy
  have hp := hd.trans he
  have hq : 0 ≤ E⁻¹-2*(E+y)⁻¹+(E+2*y)⁻¹ := by
    rw [show E⁻¹-2*(E+y)⁻¹+(E+2*y)⁻¹ = 2*y^2/(E*(E+y)*(E+2*y)) by field_simp; ring]
    positivity
  apply (r.gain_le he).trans
  apply (sub_le_self _ (show 0 ≤ y/3*(E⁻¹-2*(E+y)⁻¹+(E+2*y)⁻¹) by positivity)).trans
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hd.le hy)
  rw [div_eq_mul_inv,two_mul]
  exact add_le_add (inv_anti₀ (sub_pos.mpr he) (by linarith)) le_rfl

namespace Clearance

variable (M : Clearance S w h T d γ)
include M

theorem pos (i : ι) : 0 < w i := M.hd.trans (M.high i)

theorem cauchy (b : ι → ℝ) (r : Ray d y z) :
    h * ‖HalfLine.cauchy S w b z‖ ≤
      Real.exp ((d+y)*(T-γ)/h) * ‖packet S w h b‖ := by
  have hb := cauchy_bound M.pos M.inj M.hh r.re_pos (S := S) (fun i _ => r.ne (M.high i)) b
  have hs : 1 ≤ Real.sqrt (2*(z.re/h)) := by
    rw [Real.one_le_sqrt,r.re,← mul_div_assoc,le_div_iff₀ M.hh]
    linarith [M.scale,r.hd,r.hy]
  apply hb.trans
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (div_le_self (norm_nonneg _) hs)
    (by positivity) (Real.exp_pos _).le
  rw [le_div_iff₀' M.hh]
  have hn := Finset.sum_le_sum (s := S) (fun i _ => ray_cost r (M.high i))
  rw [← Finset.mul_sum] at hn
  apply (mul_le_mul_of_nonneg_left hn M.hh.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left M.bound (add_nonneg r.hd.le r.hy)

theorem late (b : ι → ℝ) (ht : T ≤ t) :
    |signal S w h b t| ≤ lateFactor h d γ * ‖packet S w h b‖ * Real.exp (-(t-T)) := by
  let C := Real.exp (-γ*d/h)*‖packet S w h b‖*Real.exp (-(t-T))
  have hh := M.hh
  have hd := M.hd
  have hg := M.hγ
  have hc : 0 ≤ C := by unfold C; positivity
  have hb {y : ℝ} {z : ℂ} (r : Ray d y z) :
      h * ‖damp (t/h) z * HalfLine.cauchy S w b z‖ ≤ C * Real.exp (-γ*y/h) := by
    rw [norm_mul,damp_norm,r.re,mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (M.cauchy b r) (Real.exp_pos _).le).trans
    unfold C
    rw [← mul_assoc,mul_right_comm (a := Real.exp (-γ*d/h)),mul_right_comm
      (a := Real.exp (-γ*d/h) * _),← Real.exp_add,← Real.exp_add,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.exp_le_exp]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ d+y-h by linarith [r.hy,M.scale])]
  have hq := wing_estimate (damp_decays (div_pos (M.hT.trans_le ht) hh)) hd
    (fun i _ => M.high i) hh hg hc hb
  rw [show (∑ i ∈ S, (b i:ℂ)*damp (t/h) (w i)) = (signal S w h b t:ℂ) by
    rw [signal,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [damp_real,Complex.ofReal_mul,← mul_div_assoc],Complex.norm_real,Real.norm_eq_abs] at hq
  exact hq.trans_eq (by unfold C lateFactor; ring)

end Clearance

end BoundaryControl.Proof.Short
