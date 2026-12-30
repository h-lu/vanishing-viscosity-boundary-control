module

public import Solution.HalfMaximum

/-! Two vertical-line estimates for the finite Blaschke product and its correction. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


theorem vertical_gain (hv : 0 ≤ z.re) (he : z.re < E) :
    gain E z ≤ z.re * (2/(E-z.re)) := by
  have hn : 0 < E-z.re := sub_pos.mpr he
  have hp := hv.trans_lt he
  have hq : 0 < E+z.re := by positivity
  have hd : (E:ℂ)-z ≠ 0 := sub_ne_zero.mpr (fun h => he.ne' (congrArg Complex.re h))
  have hb : ‖(E:ℂ)+z‖ / ‖(E:ℂ)-z‖ ≤ (E+z.re)/(E-z.re) := by
    rw [div_le_div_iff₀ (norm_pos_iff.mpr hd) hn]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_add,zero_sub,neg_mul_neg]
    linarith only [mul_nonneg (mul_nonneg hp.le hv) (sq_nonneg z.im)]
  have hne : (E:ℂ)+z ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    simp at this
    linarith
  have h₁ := norm_pos_iff.mpr hne
  have h₂ := norm_pos_iff.mpr hd
  have hl := Real.log_le_log (div_pos h₁ h₂) hb
  rw [Real.log_div h₁.ne' h₂.ne',Real.log_div hq.ne' hn.ne'] at hl
  unfold gain
  apply (hl.trans (base_log_upper hv he)).trans
  rw [div_eq_mul_inv,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (inv_anti₀ hn (by linarith)) le_rfl) hv

theorem inverse_vertical (hw : ∀ i, 0 < w i) (hs : 0 ≤ z.re)
    (hg : ∀ i ∈ S, z.re < w i) :
    ‖(blaschke S w z)⁻¹‖ = Real.exp (∑ i ∈ S, gain (w i) z) := by
  rw [norm_inv,blaschke,norm_prod,← Finset.prod_inv_distrib,Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h₁ : (w i:ℂ)+z ≠ 0 := by
    intro h
    have hx := congrArg Complex.re h
    simp at hx
    linarith [hw i]
  have h₂ : (w i:ℂ)-z ≠ 0 :=
    sub_ne_zero.mpr (fun h => (hg i hi).ne' (congrArg Complex.re h))
  rw [gain,Real.exp_sub,Real.exp_log (norm_pos_iff.mpr h₁),
    Real.exp_log (norm_pos_iff.mpr h₂),ratio,norm_div,inv_div]

namespace Clearance
variable (M : Clearance S w h T d γ)
include M

theorem vertical_sum (hv : 0 ≤ z.re) (hd : z.re ≤ d) :
    ∑ i ∈ S, gain (w i) z ≤ (T-γ)*z.re/h := by
  rw [le_div_iff₀' M.hh,mul_comm (T-γ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left M.bound hv)
  rw [mul_left_comm,Finset.mul_sum (a := z.re)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) M.hh.le
  exact (vertical_gain hv (hd.trans_lt (M.high i))).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
      (sub_pos.mpr (M.high i)) (by linarith)) hv)

theorem vertical (hv : 0 ≤ z.re) (hd : z.re ≤ d) :
    ‖(blaschke S w z)⁻¹‖ ≤ Real.exp ((T-γ)*z.re/h) := by
  rw [inverse_vertical M.pos hv (fun i _ => hd.trans_lt (M.high i))]
  exact Real.exp_le_exp.mpr (M.vertical_sum hv hd)

theorem correction_at (b : ι → ℝ) (hv : h ≤ z.re) (hd : z.re ≤ d) :
    ‖rational S w b h z - 1‖ ≤ Real.exp (T*z.re/h) * ‖packet S w h b‖ := by
  have hp := M.hh.trans_le hv
  have hn (i : ι) (_ : i ∈ S) : (w i:ℂ) ≠ z :=
    fun h => (hd.trans_lt (M.high i)).ne' (congrArg Complex.re h)
  rw [rational,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos M.hh]
  apply (cauchy_bound M.pos M.inj M.hh hp hn b).trans
  have hs : 1 ≤ Real.sqrt (2*(z.re/h)) := by
    rw [Real.one_le_sqrt,← mul_div_assoc,le_div_iff₀ M.hh]
    linarith
  exact mul_le_mul (Real.exp_le_exp.mpr ((M.vertical_sum hp.le hd).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_self T M.hγ.le) hp.le) M.hh.le)))
    (div_le_self (norm_nonneg _) hs) (by positivity) (Real.exp_pos _).le

end Clearance

end BoundaryControl.Proof.Short
