module

public import Solution.CriticalScale
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Taylor expansion of the reflected multipliers with an absolute fourth-order error. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}


def oddLog (z : ℂ) := Complex.log (1+z) - Complex.log (1+ -z)

def logError (z : ℂ) := oddLog z - (2*z + 2*z^3/3)

theorem taylor_error (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z)-Complex.logTaylor 4 z‖ ≤ ‖z‖^4/2 := by
  apply (Complex.norm_log_sub_logTaylor_le 3 (hz.trans_lt (by norm_num))).trans
  norm_num
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) (by norm_num : (0:ℝ) < 2)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg z) 4)]

theorem odd_error (hz : ‖z‖ ≤ 1/2) : ‖logError z‖ ≤ ‖z‖^4 := by
  have he : Complex.logTaylor 4 z - Complex.logTaylor 4 (-z) = 2*z+2*z^3/3 := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
    ring
  rw [logError,oddLog,← he,sub_sub_sub_comm]
  have hn := taylor_error (z := -z) (by rwa [norm_neg])
  rw [norm_neg] at hn
  exact (norm_sub_le _ _).trans ((add_le_add (taylor_error hz) hn).trans_eq (add_halves _))

theorem odd_exp (he : 0 < E) (hz : ‖z/E‖ ≤ 1/2) :
    Complex.exp (oddLog (z/E)) = (ratio E z)⁻¹ := by
  have hu : 1+z/E ≠ 0 := fun hh => by
    rw [eq_neg_of_add_eq_zero_right hh,norm_neg,norm_one] at hz
    norm_num at hz
  have hv : 1+ - (z/E) ≠ 0 := fun hh => by
    have hn := eq_neg_of_add_eq_zero_right hh
    rw [neg_inj] at hn
    rw [hn,norm_one] at hz
    norm_num at hz
  rw [oddLog,Complex.exp_sub,Complex.exp_log hu,Complex.exp_log hv,ratio,inv_div]
  have := Complex.ofReal_ne_zero.mpr he.ne'
  rw [show 1+z/E = ((E:ℂ)+z)/E by field_simp,
    show 1+ -(z/E) = ((E:ℂ)-z)/E by field_simp; ring,div_div_div_cancel_right₀ this]

theorem order_four (hA : 0 < A) (hd : 0 < d) (hh : A*d^3 = h)
    (hr : 0 < r) (he : r ≤ E) (z : ℂ) :
    ‖d*z/E‖^4 ≤ d*‖z‖^4/(A*r)*(h/E^3) := by
  have hp := hr.trans_le he
  rw [norm_div,norm_mul,Complex.norm_of_nonneg hd.le,Complex.norm_of_nonneg hp.le,← hh]
  calc
    _ = d*‖z‖^4/(A*E)*(A*d^3/E^3) := by field_simp
    _ ≤ _ := by gcongr

end BoundaryControl.Proof.Critical
