module

public import Solution.BendBound

/-! Complex partial fractions off the real poles, with the sign at infinity retained. -/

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


open scoped Classical

def quotient (S : Finset ι) (w : ι → ℝ) (z : ℂ) :=
  ∏ i ∈ S, (((w i:ℂ)+z)/((w i:ℂ)-z))

private theorem split {u v z c : ℂ} (hu : u ≠ z) (hv : v ≠ z) (h : u ≠ v) :
    (u+z)/(u-z) * (c/(v-z)) =
      2*u/(u-z) * (c/(v-u)) + ((u+v)/(u-v)*c)/(v-z) := by
  have := sub_ne_zero.mpr hu
  have := sub_ne_zero.mpr hv
  have := sub_ne_zero.mpr h
  rw [← neg_sub u v,div_neg]
  field_simp
  ring

theorem quotient_eq (hwi : Function.Injective w) (hs : ∀ i ∈ S, (w i:ℂ) ≠ z) :
    quotient S w z = (-1:ℂ)^S.card + cauchy S w (Short.mass S w) z := by
  unfold cauchy
  induction S using Finset.induction_on generalizing z with
  | empty => simp [quotient]
  | @insert i S hi ih =>
    have hn (j : ι) (hj : j ∈ S) : (w j:ℂ) ≠ w i :=
      fun e => hi (hwi (ofReal_injective e) ▸ hj)
    have hu := hs i (Finset.mem_insert_self _ _)
    have hv (j : ι) (hj : j ∈ S) := hs j (Finset.mem_insert_of_mem hj)
    have he : (Short.mass (insert i S) w i:ℂ) = 2*w i * quotient S w (w i) := by
      rw [Short.mass,pivot,Finset.erase_insert hi,div_eq_mul_inv,← inverse_eq]
      simp [inverse,quotient]
    have hi' : quotient (insert i S) w z = (w i+z)/(w i-z) * quotient S w z :=
      Finset.prod_insert hi
    have hr : (w i+z)/(w i-z) = 2*w i/(w i-z) - 1 := by
      have := sub_ne_zero.mpr hu
      field_simp
      ring
    rw [hi',ih hv,Finset.card_insert_of_notMem hi,Finset.sum_insert hi,he,ih hn,
      mul_div_right_comm,mul_add,Finset.mul_sum,mul_add,Finset.mul_sum]
    have hsum :
        (∑ j ∈ S, (w i+z)/(w i-z)*(↑(Short.mass S w j)/(w j-z))) =
        (∑ j ∈ S, 2*w i/(w i-z)*(↑(Short.mass S w j)/((w j:ℂ)-w i))) +
        (∑ j ∈ S, ↑(Short.mass (insert i S) w j)/(w j-z)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => by
        rw [mass_insert hi hj]
        push_cast
        exact split hu (hv j hj) (hn j hj).symm
    rw [hsum,hr,pow_succ]
    ring

theorem cauchy_bound (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hz : 0 < z.re) (hs : ∀ i ∈ S, (w i:ℂ) ≠ z) :
    ‖cauchy S w (Short.mass S w) z‖ ≤ 2*‖quotient S w z‖ := by
  have hu : 1 ≤ ‖quotient S w z‖ := by
    rw [quotient,norm_prod]
    apply Finset.one_le_prod₀
    intro i hi
    rw [norm_div,one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (hs _ hi)))]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [normSq_apply,sub_re,sub_im,add_re,add_im,ofReal_re,ofReal_im]
    nlinarith [hw i]
  rw [eq_sub_of_add_eq' (quotient_eq hwi hs).symm]
  apply (norm_sub_le _ _).trans
  simp only [norm_pow,norm_neg,norm_one,one_pow]
  linarith

end Bend

end BoundaryControl.Proof.Short
