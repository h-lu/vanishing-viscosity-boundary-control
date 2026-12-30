module

public import Solution.LineGain

/-! The normalized multiplier and a bound for the correcting rational function on a left half-plane. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


theorem rational_diff (b : ι → ℝ) (h : ℝ) (hn : ∀ i ∈ S, (w i:ℂ) ≠ z) :
    DifferentiableAt ℂ (rational S w b h) z := by
  unfold rational HalfLine.cauchy
  refine (differentiableAt_const _).add ((differentiableAt_const _).mul
    (DifferentiableAt.fun_sum (fun i hi => ?_)))
  exact (differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id)
    (sub_ne_zero.mpr (hn i hi))

theorem Clearance.left_estimate (M : Clearance S w h T d γ) (hv : h ≤ v) (hd : v ≤ d)
    (hb : Real.exp (T*v/h) * ‖packet S w h b‖ ≤ 1/8) (hz : z.re ≤ v) :
    ‖rational S w b h z - 1‖ ≤ 1/8 := by
  apply half_max (g := fun z => z.re-v) (f := fun z => rational S w b h z-1)
    (by fun_prop) _ _ _ (sub_nonpos.mpr hz)
  · intro z h
    exact (rational_diff b _ (fun i _ => fun e =>
      ((sub_nonpos.mp h).trans_lt (hd.trans_lt (M.high i))).ne' (congrArg Complex.re e))).sub_const 1
  · intro z he
    have h := sub_eq_zero.mp he
    exact (M.correction_at b (h.symm ▸ hv) (h.symm ▸ hd)).trans (by rwa [h])
  · have ht := (rational_limit S w b h).sub (tendsto_const_nhds (x := (1:ℂ)))
    rw [sub_self] at ht
    filter_upwards [ht.norm.eventually_le_const (show ‖(0:ℂ)‖ < 1/8 by norm_num)] with z hz _
    exact hz

theorem rational_bound (hb : ‖rational S w b h z-1‖ ≤ 1/8) : ‖rational S w b h z‖ ≤ 2 := by
  linarith [norm_le_norm_sub_add (rational S w b h z) 1,norm_one (α := ℂ)]

namespace Multiplier
variable (A : Multiplier S w b h T)

def U (z : ℂ) :=
  Complex.exp (-((T/(2*h):ℝ):ℂ)*z) * den S w (-z) * A.m z

theorem U_entire : Differentiable ℂ A.U := by
  unfold U
  have := A.entire
  have := den_entire S w
  fun_prop

theorem U_formula (hn : ∀ i ∈ S, (w i:ℂ) ≠ z) (hn' : ∀ i ∈ S, (w i:ℂ) ≠ -z) :
    A.U z = rational S w b h z +
      damp (T/h) z * rational S w b h (-z) * (blaschke S w z)⁻¹ := by
  have h₁ := den_ne hn
  have h₂ := den_ne hn'
  have hi := A.identity z
  rw [symmetric,num_of_ne hn,num_of_ne hn'] at hi
  unfold U
  rw [quotient,inv_div]
  apply mul_left_cancel₀ h₁
  rw [show den S w z * (Complex.exp (-↑(T/(2*h))*z) * den S w (-z) * A.m z) =
      Complex.exp (-↑(T/(2*h))*z) * (den S w z*den S w (-z)*A.m z) by ring,
    ← hi,mul_add,← mul_assoc,← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add,
    ← Complex.exp_add,show -↑(T/(2*h))*z + ↑(T/(2*h))*z = (0:ℂ) by ring,Complex.exp_zero,
    one_mul,show -↑(T/(2*h))*z + ↑(T/(2*h))*(-z) = -z * ↑(T/h) by push_cast; ring]
  unfold damp
  field_simp

theorem transfer_formula {q : ℂ} (hq : q^2 = z^2+(Ω:ℂ)^2) :
    A.transfer Ω z * den S w (-q) =
      Complex.exp (↑(T/(2*h))*q) * A.U q := by
  rw [A.value hq,U,neg_mul,Complex.exp_neg]
  have hp := Complex.exp_ne_zero (↑(T/(2*h))*q)
  field_simp

end Multiplier

end BoundaryControl.Proof.Short
