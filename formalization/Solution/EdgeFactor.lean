module

public import Solution.EdgeRegular

/-! Uniform bound on the exponential correction using a shifted energy competitor at the left cut. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


variable (B : Band L a c 0)
include B


theorem shift_barrier (hh : 0 < h) (hy : y ∈ Icc 0 L)
    (he : Q L a c h y ≤ E) (hv : E+h*B.N ≤ V a L) :
    (adjusted L a E-2*barrier L y (Q L a c h) E)/h ≤ starTime L a*B.N := by
  have hm : V a y ≤ E+h*B.N := by linarith [(abs_le.mp (variation B hh hy)).1]
  have hp := phase_test B hy hm hv
  have hq : barrier L y (V a) (E+h*B.N) ≤ barrier L y (Q L a c h) E := by
    apply intervalIntegral.integral_mono_on hy.2
      ((((cont_V B.ha.continuousOn).sub continuousOn_const).sqrt.mono
        (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)
      ((((q_smooth B h).continuousOn.sub continuousOn_const).sqrt.mono
        (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)
    intro x hx
    exact Real.sqrt_le_sqrt (by simp only [Pi.sub_apply]; linarith only [(abs_le.mp
      (variation B hh (Icc_subset_Icc_left hy.1 hx))).1])
  have ha := A_mono L B.ha.continuousOn (le_add_of_nonneg_right (a := E) (mul_pos hh B.npos).le)
  rw [div_le_iff₀ hh]
  unfold adjusted at *
  linarith only [hp,hq,ha]

omit B in
theorem ratio_bound (U : Window L y z E r k N (Q L a c h)) :
    ratio L h y a c E ≤ 2 := by
  have hp := U.size
  have h₁ := (show 0 < r^2/2 by positivity).trans_le U.fall
  have h₂ := (show 0 < r^2/2 by positivity).trans_le
    (U.rise L (right_mem_Icc.mpr U.last.le))
  rw [ratio,div_le_iff₀ (Real.sqrt_pos_of_pos h₁)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt h₂.le,mul_pow,Real.sq_sqrt h₁.le]
  linarith only [U.endBound,U.fall]

theorem multiplier_bound (U : Window L y z E r k N (Q L a c h))
    (hh : 0 < h) (hv : E+h*B.N ≤ V a L) :
    multiplier L h y a c E ≤ 2*Real.exp (starTime L a*B.N) := by
  have he := sub_nonneg.mp ((show 0 ≤ r^2/2 by positivity).trans U.fall)
  exact mul_le_mul (ratio_bound U)
    (Real.exp_le_exp.mpr (shift_barrier B hh ⟨U.left,U.total.le⟩ he hv))
    (Real.exp_pos _).le (by norm_num)

end BoundaryControl.Proof.Endpoint.Edge
