module

public import Solution.Adiabatic

/-! Corrected scalar forms with integrable relative error in allowed and forbidden intervals. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


def growing (u v b : ℝ) := u+v+b/2*(u-v)
def rotating (u v b : ℝ) := u^2+v^2+2*b*(u*v)

theorem growing_error (hu : 0 ≤ x) (hv : 0 ≤ y) (hb : |b| ≤ 1)
    (hf : |f| + |d*b| ≤ r) :
    |growing x y b - (x+y)| ≤ |b|/2*(x+y) ∧
    |f/2*(x-y)+b/2*d*(x+y)| ≤ r*growing x y b := by
  have he : |x-y| ≤ x+y := by rw [abs_le]; constructor <;> linarith
  have h (z : ℝ) : |z/2*(x-y)| ≤ |z|/2*(x+y) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have ha : |growing x y b - (x+y)| ≤ |b|/2*(x+y) := by
    rw [growing,add_sub_cancel_left]
    exact h b
  have hl : (x+y)/2 ≤ growing x y b := by
    linarith [(abs_le.mp ha).1,mul_le_mul_of_nonneg_right hb (add_nonneg hu hv)]
  have hr : 0 ≤ r := le_trans (by positivity) hf
  refine ⟨ha,(abs_add_le _ _).trans ?_⟩
  rw [abs_mul (b/2*d),show b/2*d = d*b/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (add_nonneg hu hv)]
  linarith only [h f,mul_le_mul_of_nonneg_right hf (add_nonneg hu hv),
    mul_le_mul_of_nonneg_left hl hr]

theorem rotating_error (hb : |b| ≤ 1/2) (hf : |f| ≤ r) :
    |rotating x y b - (x^2+y^2)| ≤ |b| *(x^2+y^2) ∧
    |2*f*(x*y)| ≤ 2*r*rotating x y b := by
  have h (z : ℝ) : |2*z*(x*y)| ≤ |z| *(x^2+y^2) := by
    rw [show 2*z*(x*y) = z*(2*x*y) by ring,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (x+y),sq_nonneg (x-y)]
  have ha : |rotating x y b - (x^2+y^2)| ≤ |b| *(x^2+y^2) := by
    rw [rotating,add_sub_cancel_left]
    exact h b
  have hs : 0 ≤ x^2+y^2 := by positivity
  have hl : x^2+y^2 ≤ 2*rotating x y b := by
    linarith [(abs_le.mp ha).1,mul_le_mul_of_nonneg_right hb hs]
  refine ⟨ha,(h f).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hf hs,
    mul_le_mul_of_nonneg_left hl ((abs_nonneg _).trans hf)]

theorem growing_deriv (hb : HasDerivAt w f t) (he : w t*p = d)
    (hu : HasDerivAt u (p*v t+d*u t) t)
    (hv : HasDerivAt v (1*p*u t-d*v t) t) :
    HasDerivAt (fun x => growing (u x) (v x) (w x))
      (growing (u t) (v t) (w t)*p + (f/2*(u t-v t)+w t/2*d*(u t+v t))) t := by
  convert (hu.add hv).add ((hb.div_const 2).mul (hu.sub hv)) using 1 <;> try rfl
  simp only [Pi.sub_apply,growing]
  rw [← he]
  ring

theorem rotating_deriv (hb : HasDerivAt w f t) (he : w t*p = d)
    (hu : HasDerivAt u (p*v t+d*u t) t)
    (hv : HasDerivAt v (-1*p*u t-d*v t) t) :
    HasDerivAt (fun x => rotating (u x) (v x) (w x)) (2*f*(u t*v t)) t := by
  convert ((hu.pow 2).add (hv.pow 2)).add ((hb.const_mul 2).mul (hu.mul hv)) using 1 <;> try rfl
  simp only [Pi.mul_apply,Nat.cast_ofNat]
  rw [← he]
  ring

end BoundaryControl.Proof.Turning
