module

public import Solution.SlitFractions

/-! Initial value and forcing term of the real pole response. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


open scoped Classical

def pulse (S : Finset ι) (w : ι → ℝ) (t : ℝ) (i : ι) :=
  reflectOne S w i * Real.exp (-w i*t) / (w i+1)

def shaped (S : Finset ι) (w : ι → ℝ) (s t : ℝ) :=
  ∑ i ∈ S, pulse S w t i / (w i-s)

theorem pulse_le (S : Finset ι) (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (ht : 0 ≤ t) : |∑ i ∈ S, pulse S w t i| ≤ 1 := by
  simpa only [pulse,mul_zero,add_zero] using damped_reflection S hw hwi ht (le_refl 0)

theorem pulse_zero (S : Finset ι) (w : ι → ℝ) (i : ι) :
    pulse S w 0 i = mass S w i / (w i+1)^2 := by
  simp only [pulse,reflectOne,mass,mul_zero,Real.exp_zero,mul_one,div_eq_mul_inv,
    mul_inv_rev,← inv_pow]
  ring

theorem pole_start (hw : ∀ i, 1 < w i) (hwi : Function.Injective w) (hs : 0 < s)
    (hg : ∀ i ∈ S, s < w i) :
    inverse S w s ≤ (s+1)^2 * shaped S w s 0 + (s+2) := by
  have hp (i : ι) := zero_lt_one.trans (hw i)
  have hv : inverse S w (-1) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i _; exact div_nonneg (by linarith [hw i]) (by linarith [hw i])
    exact fun i _ => (div_le_one (by linarith [hw i])).mpr (by linarith)
  have he : inverse S w s = inverse S w (-1) +
      (s+1)*(∑ i ∈ S, pulse S w 0 i) + (s+1)^2 * shaped S w s 0 := by
    rw [inverse_expand hwi (fun i hi => (hg _ hi).ne'),
      inverse_expand hwi (fun i _ => by linarith [hw i]),shaped,Finset.mul_sum,
      Finset.mul_sum,add_assoc,add_assoc,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [pulse_zero,sub_neg_eq_add]
    have h₁ : 0 < w i + 1 := by linarith [hw i]
    have h₂ := sub_pos.mpr (hg i hi)
    field_simp
    ring
  have ht := (le_abs_self _).trans (pulse_le S hp hwi le_rfl)
  linarith only [he,hv,mul_le_mul_of_nonneg_left ht (show 0 ≤ s+1 by positivity)]

theorem shaped_cont (S : Finset ι) (w : ι → ℝ) (s : ℝ) : Continuous (shaped S w s) := by
  unfold shaped pulse
  fun_prop

theorem shaped_deriv (hg : ∀ i ∈ S, w i ≠ s) (t : ℝ) :
    HasDerivAt (shaped S w s) (-s * shaped S w s t - ∑ i ∈ S, pulse S w t i) t := by
  rw [shaped,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum (A := fun i x => pulse S w x i/(w i-s)) (fun i hi => ?_)
  have hne := sub_ne_zero.mpr (hg i hi)
  convert (((((hasDerivAt_id' t).const_mul (-w i)).exp.const_mul
    (reflectOne S w i)).div_const (w i+1)).div_const (w i-s)) using 1
  · rfl
  unfold pulse
  by_cases h : w i + 1 = 0
  · simp [h]
  field_simp
  ring

end BoundaryControl.Proof.Short
