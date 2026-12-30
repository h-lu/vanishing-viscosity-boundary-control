module

public import Solution.Crossing

/-! Rescaling of the potential and the forbidden action, including the terminal normalization. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}

namespace Crossing

variable (C : Crossing M L y b h q w)

include C


theorem pot_deriv (ht : t ∈ Ioo (-leftLen L b h (w b)) (rightLen y b h (w b))) :
    HasDerivAt (pot b h (w b) q) (grad b h (w b) w t) t := by
  convert ((C.dq _ (C.maps' ht)).comp t (coord_deriv _ _ _ _)).div_const (rate h (w b)^2)
    using 1 <;> try rfl
  have hw := C.slope
  have hs := C.sp
  rw [grad,C.rate_sq]
  field_simp

theorem grad_deriv (ht : t ∈ Ioo (-leftLen L b h (w b)) (rightLen y b h (w b))) :
    ∃ f, HasDerivAt (grad b h (w b) w) f t ∧
     |f| * (leftLen L b h (w b) + rightLen y b h (w b)) ≤ M := by
  obtain ⟨f,hf,he⟩ := C.dw _ (C.maps' ht)
  have hw := C.slope
  have hs := C.sp
  refine ⟨_,(hf.comp t (coord_deriv _ _ _ _)).neg.div_const (w b),?_⟩
  rw [span,abs_div,abs_neg,abs_mul,abs_neg,abs_of_pos hs,abs_of_pos hw]
  field_simp
  rwa [mul_comm (w b)]

theorem pot_low (ht : t ∈ Icc (-leftLen L b h (w b)) (rightLen y b h (w b))) :
    |t| ≤ M * |pot b h (w b) q t| := by
  have he := C.low _ (C.maps ht)
  rw [show coord b h (w b) t - b = -(scale h (w b)*t) by unfold coord; ring,
    abs_neg,abs_mul,abs_of_pos C.sp] at he
  have hw := C.slope
  have hs := C.sp
  rw [pot,C.rate_sq,abs_div,abs_of_pos (mul_pos hs hw),mul_div_assoc',
    le_div_iff₀ (mul_pos hs hw)]
  linarith only [he]

theorem pot_sign (ht : t ∈ Icc (-leftLen L b h (w b)) (rightLen y b h (w b))) :
    t * pot b h (w b) q t ≤ 0 := by
  have he := C.sign _ (C.maps ht)
  rw [show coord b h (w b) t - b = -(scale h (w b)*t) by unfold coord; ring,
    neg_mul,neg_nonneg,mul_assoc] at he
  rw [pot,mul_div_assoc']
  exact div_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right he C.sp) (sq_nonneg _)

theorem grad_bound (ht : t ∈ Icc (-leftLen L b h (w b)) (rightLen y b h (w b))) :
    |grad b h (w b) w t| ≤ M := by
  rw [grad,abs_div,abs_neg,abs_of_pos C.slope,div_le_iff₀ C.slope]
  exact C.high _ (C.maps ht)

theorem high_end : 0 < q L := by
  have ht := right_mem_Icc.mpr (C.lb.trans C.rb).le
  have hp := (mul_pos (abs_pos.mpr (sub_ne_zero.mpr C.rb.ne')) C.slope).trans_le (C.low _ ht)
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right (C.sign _ ht) (sub_pos.mpr C.rb))
    (fun he => by simp [← he] at hp)

theorem low_end : 0 < -q y := by
  have ht := left_mem_Icc.mpr (C.lb.trans C.rb).le
  have hp := (mul_pos (abs_pos.mpr (sub_ne_zero.mpr C.lb.ne)) C.slope).trans_le (C.low _ ht)
  have hg := C.sign _ ht
  apply lt_of_le_of_ne _ (fun he => by rw [eq_neg_iff_add_eq_zero,zero_add] at he; simp [he] at hp)
  exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right hg (sub_neg.mpr C.lb))

theorem area :
    (∫ t in -leftLen L b h (w b)..0, Real.sqrt (pot b h (w b) q t)) =
      (∫ x in b..L, Real.sqrt (q x))/h := by
  have hq (x : ℝ) : Real.sqrt (q x / rate h (w b)^2) = Real.sqrt (q x)/rate h (w b) := by
    rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq C.rp.le]
  simp_rw [pot,hq]
  rw [intervalIntegral.integral_div]
  unfold coord
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sqrt (q (b-t))) C.sp.ne',
    intervalIntegral.integral_comp_sub_left (fun t => Real.sqrt (q t)) b,mul_zero,sub_zero,
    show b-scale h (w b)*(-leftLen L b h (w b)) = L from C.left,smul_eq_mul,rate]
  have hs := C.sp
  have hh := C.hh
  field_simp

end Crossing

end BoundaryControl.Proof.Turning
