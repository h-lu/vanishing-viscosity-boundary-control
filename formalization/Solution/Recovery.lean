module

public import Solution.Fences

/-! A vertical inversion identity for testing any finite observation without an infinite Fourier transform. -/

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


structure Test (T C : ℝ) (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  right : HalfTail (fun z => 0 ≤ z.re) f
  left : HalfTail (fun z => z.re ≤ 0) (fun z => damp (-T) z * f z)
  pos : 0 ≤ C
  bound : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ C/(1+z.im^2)

def readout (s E : ℝ) (z : ℂ) := (1 - damp (-s) z * (Real.exp (-E*s):ℂ)) / ((E:ℂ)-z)

theorem axis_ne (he : 0 < E) (y : ℝ) : (E:ℂ) ≠ path 0 I y := by
  intro h
  have := congrArg re h
  simp [path] at this
  linarith

theorem Test.limit (H : Test T C f) (he : 0 < E) :
    Tendsto (fun R => axis R (fun z => f z * readout T E z))
      atTop (𝓝 (residue * f E)) := by
  let g := fun z => damp (-T) z * f z
  have hg : Differentiable ℂ g := by
    have hf := H.entire
    unfold g damp
    fun_prop
  have h₁ := fence_zero (B := id) he H.right (fun R hR => abs_of_pos hR)
    (fun R hR z hz => by rw [id,uIcc_of_le hR.le] at hz; exact hz.1)
  have h₂ := fence_zero (B := fun R => -R) he H.left
    (fun R hR => by rw [abs_neg,abs_of_pos hR])
    (fun R hR z hz => by rw [uIcc_of_ge (neg_nonpos.mpr hR.le)] at hz; exact hz.2)
  have ht := ((tendsto_const_nhds (x := residue * f E)).sub h₁).add
    (h₂.const_mul (Real.exp (-E*T):ℂ))
  rw [sub_zero,mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop E] with R hR
  have r := rect_right he hR H.entire
  have l := rect_left he (he.trans hR) hg
  change residue * f E - fence R R _ + (Real.exp (-E*T):ℂ)*fence (-R) R
    (fun z => g z/(↑E-z)) = _
  rw [← r,add_sub_cancel_right,eq_neg_of_add_eq_zero_right l,mul_neg,← sub_eq_add_neg]
  unfold axis arc
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (arc_integrable H.entire.continuous (fun t _ => axis_ne he t))
    ((arc_integrable hg.continuous (fun t _ => axis_ne he t)).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  unfold readout g
  ring

def readings (S : Finset ι) (w b : ι → ℝ) (s : ℝ) (z : ℂ) :=
  ∑ i ∈ S, (b i:ℂ)*readout s (w i) z

theorem Test.limits (H : Test T C f) (hw : ∀ i ∈ S, 0 < w i) (b : ι → ℝ) :
    Tendsto (fun R => axis R (fun z => f z * readings S w b T z))
      atTop (𝓝 (residue * ∑ i ∈ S, (b i:ℂ) * f (w i))) := by
  have ht := tendsto_finsetSum S (fun i hi => (H.limit (hw i hi)).const_mul (b i:ℂ))
  rw [Finset.mul_sum,Finset.sum_congr rfl
    (show ∀ i ∈ S, residue * ((b i:ℂ)*f (w i)) = (b i:ℂ)*(residue*f (w i))
      from fun i _ => mul_left_comm _ _ _)]
  apply ht.congr
  intro R
  have hv (i : ι) (hi : i ∈ S) : IntervalIntegrable
      (fun y => (b i:ℂ)*(I*(f (path 0 I y)*readout T (w i) (path 0 I y)))) volume (-R) R := by
    have hn (y : ℝ) : (w i:ℂ) - path 0 I y ≠ 0 := sub_ne_zero.mpr (axis_ne (hw i hi) y)
    have := H.entire.continuous
    have := path_cont 0 I
    unfold readout damp
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold axis arc
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hv]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [readings,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end BoundaryControl.Proof.Short
