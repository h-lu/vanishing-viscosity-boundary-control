module

public import Solution.ComplexMass

/-! A sharp slope bound for each logarithmic factor along the hyperbola. -/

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


variable {q : ℝ}

def high (d q s : ℝ) := (q+s)^2 + (s^2-d^2)
def low (d q s : ℝ) := (q-s)^2 + (s^2-d^2)
def logSq (d q s : ℝ) := Real.log (high d q s) - Real.log (low d q s)

theorem high_pos (hd : 0 < d) (hq : d < q) (hs : d ≤ s) :
    0 < high d q s := by
  unfold high
  exact add_pos_of_pos_of_nonneg (by have := hd.trans hq; have := hd.trans_le hs; positivity)
    (sub_nonneg.mpr (pow_le_pow_left₀ hd.le hs 2))

theorem low_pos (hd : 0 < d) (hq : d < q) (hs : d ≤ s) :
    0 < low d q s := by
  unfold low
  rcases hs.eq_or_lt with rfl|h
  · simpa using sq_pos_of_pos (sub_pos.mpr hq)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by nlinarith)

theorem logSq_deriv (hd : 0 < d) (hq : d < q) (hs : d ≤ s) :
    HasDerivAt (logSq d q) ((2*(q+s)+2*s)/high d q s -
      (-2*(q-s)+2*s)/low d q s) s := by
  have ht := hasDerivAt_id' s
  have ha : HasDerivAt (high d q) (2*(q+s)+2*s) s := by
    convert (((ht.const_add q).pow 2).add ((ht.pow 2).sub_const (d^2))) using 1
    · rfl
    norm_num
  have hb : HasDerivAt (low d q) (-2*(q-s)+2*s) s := by
    convert (((ht.const_sub q).pow 2).add ((ht.pow 2).sub_const (d^2))) using 1
    · rfl
    norm_num
  exact (ha.log (high_pos hd hq hs).ne').sub (hb.log (low_pos hd hq hs).ne')

theorem slope_le (hd : 1 ≤ d) (hq : d < q) (hs : d ≤ s) :
    (2*(q+s)+2*s)/high d q s - (-2*(q-s)+2*s)/low d q s ≤ 4*q/(q^2+1) := by
  have hd' := zero_lt_one.trans_le hd
  have h₁ := high_pos hd' hq hs
  have h₂ := low_pos hd' hq hs
  have hp := hd'.trans hq
  have hc : (q^2-d^2)^2 ≤ high d q s * low d q s := by
    unfold high low
    linarith only [mul_nonneg (sq_nonneg s)
      (sub_nonneg.mpr (pow_le_pow_left₀ hd'.le hs 2))]
  have hm : (q^2-d^2-2*s^2)*(q^2+1) ≤ (q^2-d^2)^2 := by
    have hu : 1 ≤ d^2 := by nlinarith
    have hv : d^2 ≤ s^2 := pow_le_pow_left₀ hd'.le hs 2
    linarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hu),
      mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hv),sq_nonneg d,sq_nonneg s,sq_nonneg (d^2)]
  rw [div_sub_div _ _ h₁.ne' h₂.ne',div_le_div_iff₀ (mul_pos h₁ h₂) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm.trans hc) (by positivity : 0 ≤ 4*q))
  unfold high low
  exact le_of_eq (by ring)

theorem logSq_bound (hd : 1 ≤ d) (hq : d < q) (hs : d ≤ s) :
    logSq d q s ≤ logSq d q d + 4*q/(q^2+1)*(s-d) := by
  let f := fun x => 4*q/(q^2+1)*x - logSq d q x
  have h (x) (hx : x ∈ Icc d s) :
      ∃ r, HasDerivAt f r x ∧ 0 ≤ r :=
    ⟨_,((hasDerivAt_id' x).const_mul _).sub
      (logSq_deriv (zero_lt_one.trans_le hd) hq hx.1),
      by simpa using sub_nonneg.mpr (slope_le hd hq hx.1)⟩
  have hm : MonotoneOn f (Icc d s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨r,hr,h⟩ := h x (interior_subset hx)
    rwa [hr.deriv]
  have ht := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  unfold f at ht
  linarith

theorem quotient_factor (hd : 1 ≤ d) (hq : d < q) (t : ℝ) :
    ‖((q:ℂ)+path d t)/((q:ℂ)-path d t)‖ ≤
      (q+d)/(q-d) * Real.exp (2*q/(q^2+1)*(radius d t-d)) := by
  have hd' := zero_lt_one.trans_le hd
  have hp := hd'.trans hq
  have hs := shift_le_radius d t
  have hv := logSq_bound hd hq hs
  have he : ‖((q:ℂ)+path d t)/((q:ℂ)-path d t)‖^2 =
      high d q (radius d t) / low d q (radius d t) := by
    rw [norm_div,div_pow,Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,add_re,sub_re,add_im,sub_im,ofReal_re,ofReal_im,
      path_re,path_im,high,low,← sq,radius_sq]
    ring
  have hb := sub_pos.mpr hq
  have ha := add_pos hp hd'
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,sq (Real.exp _),← Real.exp_add,← Real.exp_log
    (show 0 < ((q+d)/(q-d))^2 by positivity),← Real.exp_add,← Real.exp_log
    (div_pos (high_pos hd' hq hs) (low_pos hd' hq hs)),Real.exp_le_exp,
    Real.log_div (high_pos hd' hq hs).ne' (low_pos hd' hq hs).ne',div_pow,
    Real.log_div (by positivity) (by positivity)]
  have h₀ : logSq d q d = Real.log ((q+d)^2)-Real.log ((q-d)^2) := by simp [logSq,high,low]
  rw [h₀] at hv
  unfold logSq at hv
  convert hv using 1
  ring

end Bend

end BoundaryControl.Proof.Short
