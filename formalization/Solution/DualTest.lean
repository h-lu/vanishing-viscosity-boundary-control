module

public import Solution.Physical
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite-time dual estimate for an entire transform with integrable imaginary-axis envelope. -/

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


theorem observed_nonneg (S : Finset ι) (w b : ι → ℝ) (h T : ℝ) : 0 ≤ observed S w b h T :=
  Real.sqrt_nonneg _

theorem Test.estimate (H : Test (T/h) C f) (hw : ∀ i ∈ S, 0 < w i) (hh : 0 < h)
    (b : ι → ℝ) (ht : 0 ≤ T) :
    ‖∑ i ∈ S, (b i:ℂ) * f (w i)‖ ≤ C * (Real.sqrt T * observed S w b h T / h) := by
  let M := Real.sqrt T * observed S w b h T / h
  have hm : 0 ≤ M := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (observed_nonneg _ _ _ _ _)) hh.le
  have hv : ‖residue * ∑ i ∈ S, (b i:ℂ) * f (w i)‖ ≤ C*M*Real.pi := by
    apply le_of_tendsto (H.limits hw b).norm
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    have hb (y : ℝ) : ‖I * (f (path 0 I y) * readings S w b (T/h) (path 0 I y))‖ ≤
        C*M*(1+y^2)⁻¹ := by
      have hz : (path 0 I y).re = 0 := by simp [path]
      have hf := H.bound _ hz
      rw [show (path 0 I y).im = y by simp [path]] at hf
      rw [norm_mul,norm_I,one_mul,norm_mul]
      apply (mul_le_mul hf (readings_le hw hh hz b ht) (norm_nonneg _) (by
        have := H.pos; positivity)).trans_eq
      unfold M
      ring
    have hi : Continuous (fun y : ℝ => C*M*(1+y^2)⁻¹) := by
      have hn (y : ℝ) : 1+y^2 ≠ 0 := by positivity
      fun_prop
    apply (intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ R)
      (Eventually.of_forall fun y _ => hb y) (hi.intervalIntegrable _ _)).trans
    rw [intervalIntegral.integral_const_mul,integral_inv_one_add_sq]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg H.pos hm)
    linarith [Real.arctan_lt_pi_div_two R,Real.neg_pi_div_two_lt_arctan (-R)]
  rw [norm_mul,residue,norm_mul,norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_ofNat] at hv
  have hi := mul_nonneg Real.pi_pos.le
    (norm_nonneg (∑ i ∈ S, (b i:ℂ) * f (w i)))
  change _ ≤ C*M
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [hi,hv]

end BoundaryControl.Proof.Short
