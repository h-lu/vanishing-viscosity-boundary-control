module

public import Solution.BendSum

/-! The exponential majorant on the hyperbola yields a window-independent point estimate. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}

namespace Bend


theorem exp_integral (hγ : 0 < γ) (hr : 0 ≤ R) :
    (∫ t in -R..R, Real.exp (-γ*|t|)) ≤ 2/γ := by
  let q := fun t : ℝ => Real.exp (-γ*|t|)
  have hc : Continuous q := by unfold q; fun_prop
  have he : (∫ t in -R..(0:ℝ), q t) = ∫ t in (0:ℝ)..R, q t := by
    simpa only [q,neg_zero,abs_neg] using
      (intervalIntegral.integral_comp_neg q (a := 0) (b := R)).symm
  have hf : (∫ t in (0:ℝ)..R, q t) = ∫ t in (0:ℝ)..R, Real.exp (-γ*t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    intro t ht
    simp only [q,abs_of_nonneg ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) 0)
    (hc.intervalIntegrable 0 R),he,hf,intervalIntegral.integral_comp_mul_left Real.exp
      (neg_ne_zero.mpr hγ.ne'),integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  field_simp
  linarith [Real.exp_pos (-(γ*R))]

theorem along_bound (hd : 1 < d) (hγ : 0 < γ) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hb : ∀ t, ‖f (path d t)‖ ≤ C*Real.exp (-γ*|t|)) :
    ‖along d R f‖ ≤ 2*C*(2/γ) := by
  have hm (t : ℝ) (_ : t ∈ Ioc (-R) R) :
      ‖tangent d t * f (path d t)‖ ≤ 2*C * Real.exp (-γ*|t|) := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (tangent_norm (zero_lt_one.trans hd) _) (hb t) (norm_nonneg _) (by norm_num)
  apply (intervalIntegral.norm_integral_le_of_norm_le (neg_le_self hr) (Eventually.of_forall hm)
    ((show Continuous (fun t => 2*C * Real.exp (-γ*|t|)) by fun_prop).intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (exp_integral hγ hr) (by positivity)

theorem bound (hf : Decay d f) (hd : 1 < d) (hw : ∀ i ∈ S, d < w i) (hγ : 0 < γ)
    (hc : 0 ≤ C)
    (hb : ∀ t, ‖f (path d t) * cauchy S w b (path d t)‖ ≤ C * Real.exp (-γ*|t|)) :
    ‖∑ i ∈ S, (b i:ℂ) * f (w i)‖ ≤ costFactor γ * C := by
  have ht : ‖Contour.residue * ∑ i ∈ S, (b i:ℂ) * f (w i)‖ ≤ 2*C*(2/γ) := by
    apply le_of_tendsto (evaluate hf hd hw b).norm
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
    exact along_bound hd hγ hr hc hb
  rw [norm_mul,Contour.residue,norm_mul,norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_ofNat] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*Real.pi)
  apply ht.trans_eq
  unfold costFactor
  field_simp

end Bend

end BoundaryControl.Proof.Short
