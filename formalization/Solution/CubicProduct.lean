module

public import Solution.OddLog

/-! Summation of the fourth-order error and cancellation of the transit phase. -/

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


def errors (S : Finset (Level L a c h)) (d : ℝ) (z : ℂ) :=
  ∑ i ∈ S, logError (d*z/i.energy)

def pivotTerm (S : Finset (Level L a c h)) (d : ℝ) (z : ℂ) :=
  damp (tauReal L a/h) (d*z) * (blaschke S Level.energy (d*z))⁻¹

theorem small_nodes (G : Gapped L a c h) (hd : 0 < d)
    (hs : d*‖z‖ ≤ Band.gap L a 0/2) (i : Level L a c h) :
    ‖d*z/i.energy‖ ≤ 1/2 := by
  rw [norm_div,norm_mul,Complex.norm_of_nonneg hd.le,Complex.norm_of_nonneg (G.positive i).le,
    div_le_iff₀ (G.positive i)]
  linarith only [hs,G.energy i]

theorem errors_bound (G : Gapped L a c h) (hd : 0 < d) (hA : 0 < A) (hh : A*d^3 = h)
    (hs : d*‖z‖ ≤ Band.gap L a 0/2) (S : Finset (Level L a c h)) :
    ‖errors S d z‖ ≤ d*‖z‖^4/(A*Band.gap L a 0)*third S := by
  rw [errors,third,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ => (odd_error (small_nodes G hd hs i)).trans
    (order_four hA hd hh G.B.gap_pos (G.energy i) z)

theorem odd_sum (G : Gapped L a c h) (hd : 0 < d) (hA : 0 < A) (hh : A*d^3 = h)
    (S : Finset (Level L a c h)) (z : ℂ) :
    (∑ i ∈ S, oddLog (d*z/i.energy)) =
      (↑(2*d/h):ℂ)*z*weight S 0 + (↑(2/(3*A)):ℂ)*z^3*third S + errors S d z := by
  simp only [weight,third,errors,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logError,add_zero]
  push_cast
  have hu := Complex.ofReal_ne_zero.mpr (G.positive i).ne'
  have hd' := Complex.ofReal_ne_zero.mpr hd.ne'
  have ha := Complex.ofReal_ne_zero.mpr hA.ne'
  have he : (h:ℂ) = (A:ℂ)*d^3 := by exact_mod_cast hh.symm
  rw [he]
  field_simp
  ring

theorem pivot_formula (G : Gapped L a c h) (hd : 0 < d) (hA : 0 < A) (hh : A*d^3 = h)
    (hs : d*‖z‖ ≤ Band.gap L a 0/2) (S : Finset (Level L a c h)) :
    pivotTerm S d z = Complex.exp
      (↑(d*((2*weight S 0-tauReal L a)/h))*z +
        (↑(2/(3*A)):ℂ)*z^3*third S + errors S d z) := by
  have he : (blaschke S Level.energy (d*z))⁻¹ =
      Complex.exp (∑ i ∈ S, oddLog (d*z/i.energy)) := by
    rw [blaschke,Complex.exp_sum,← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => (odd_exp (G.positive i) (small_nodes G hd hs i)).symm
  rw [pivotTerm,damp,he,odd_sum G hd hA hh,← Complex.exp_add]
  congr 1
  push_cast
  ring

end BoundaryControl.Proof.Critical
