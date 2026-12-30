module

public import Solution.Smoothing

/-! Passing from a centered entire interpolant to a finite-time test with the required decay at both ends. -/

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


def mollify (s : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  damp s z * f z * smooth z ^ 2

theorem smooth_decay (hz : 1 ≤ ‖z‖) :
    ‖z‖*‖smooth z‖^2 ≤ 4*Real.exp (2 * max 0 (-z.re)) := by
  have hs := smooth_bound (z := z)
  have ht : ‖smooth z‖*‖z‖ ≤ 2*Real.exp (max 0 (-z.re)) := by
    linarith only [hs,Real.one_le_exp_iff.mpr (le_max_left 0 (-z.re)),
      Real.exp_le_exp.mpr (le_max_right 0 (-z.re))]
  have hb := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht 2
  rw [mul_pow,mul_pow,sq (Real.exp _),← Real.exp_add,← two_mul] at hb
  have hn := mul_le_mul_of_nonneg_right hz (norm_nonneg z)
  nlinarith only [hb,mul_le_mul_of_nonneg_left hn (sq_nonneg ‖smooth z‖)]

theorem scaled_bound (hf : ‖f z‖ ≤ C*Real.exp (s*|z.re|)) (hz : 1 ≤ ‖z‖) (hc : 0 < C) :
    ‖z‖ * ‖mollify s f z‖ ≤ 4*C*Real.exp (-z.re*s+s*|z.re|+2*max 0 (-z.re)) := by
  rw [mollify,norm_mul,norm_mul,norm_pow,damp_norm]
  apply le_trans _ (le_of_eq (show (Real.exp (-z.re*s)*(C*Real.exp (s*|z.re|))) *
    (4*Real.exp (2*max 0 (-z.re))) = _ by rw [Real.exp_add,Real.exp_add]; ring))
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le) (smooth_decay hz)
    (by positivity) (by positivity)

structure Centered (s C : ℝ) (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  pos : 0 ≤ C
  bound : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ C
  growth : ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in infinity, ‖f z‖ ≤ K*Real.exp (s*|z.re|)

theorem Centered.test (H : Centered s C f) (ht : 2*s+2 ≤ T) :
    Test T (8*C) (mollify s f) := by
  obtain ⟨K,hK,hg⟩ := H.growth
  have hx : ∀ᶠ z in infinity, ‖z‖ * ‖mollify s f z‖ ≤
      4*K*Real.exp (-z.re*s+s*|z.re|+2*max 0 (-z.re)) := by
    filter_upwards [hg,norm_limit.eventually (eventually_ge_atTop 1)] with z hz hr
    exact scaled_bound hz hr hK
  refine ⟨?_,⟨4*K,by positivity,?_⟩,⟨4*K,by positivity,?_⟩,
    mul_nonneg (by norm_num) H.pos,?_⟩
  · have hf := H.entire
    have hm := smooth_entire
    unfold mollify damp
    fun_prop
  · filter_upwards [hx] with z hz hp
    apply hz.trans
    rw [abs_of_nonneg hp,max_eq_left (neg_nonpos.mpr hp),
      show -z.re*s+s*z.re+2*0=0 by ring,Real.exp_zero,mul_one]
  · filter_upwards [hx] with z hz hp
    rw [norm_mul,damp_norm,mul_left_comm]
    apply (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans
    rw [mul_left_comm,← Real.exp_add,abs_of_nonpos hp,max_eq_right (neg_nonneg.mpr hp)]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hp]
  intro z hz
  rw [mollify,norm_mul,norm_mul,norm_pow,damp_norm,hz,neg_zero,zero_mul,Real.exp_zero,one_mul]
  apply (mul_le_mul (H.bound z hz) (smooth_axis hz) (sq_nonneg _) H.pos).trans_eq
  ring

end BoundaryControl.Proof.Short
