module

public import Solution.BendSlope

/-! Real parts in the entire integration domain and a sharp norm bound on the hyperbola. -/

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


theorem gt_one (hz : z ∈ domain) : 1 < ‖z‖ :=
  lt_of_lt_of_le (show 1 < z.re from hz) (re_le_norm z)

theorem ne_zero (hz : z ∈ domain) : z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (gt_one hz))

theorem inv_norm (hz : z ∈ domain) : ‖z⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (gt_one hz).le

theorem height_lower (hΩ : 0 < Ω) (hz : z ∈ domain) : Ω/2 ≤ (height Ω z).re := by
  have hv : 1 < z.re := hz
  have hi : 0 ≤ z⁻¹.re := by
    rw [inv_re,normSq_eq_norm_sq]
    exact div_nonneg (zero_lt_one.trans hv).le (sq_nonneg _)
  rw [height,show (Ω:ℂ)/2=↑(Ω/2) by push_cast; rfl,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,add_re]
  nlinarith

theorem energy_lower (hΩ : 0 < Ω) (hz : z ∈ domain) :
    Ω/2*(z.re-1) ≤ (energy Ω z).re := by
  have hi := (re_le_norm z⁻¹).trans (inv_norm hz)
  rw [energy,show (Ω:ℂ)/2=↑(Ω/2) by push_cast; rfl,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re]
  nlinarith

theorem energy_pos (hΩ : 0 < Ω) (hz : z ∈ domain) : 0 < (energy Ω z).re :=
  (mul_pos (half_pos hΩ) (sub_pos.mpr (show 1 < z.re from hz))).trans_le (energy_lower hΩ hz)

theorem height_div (hΩ : 0 < Ω) (hz : z ∈ domain) :
    ‖height Ω z / z‖ ≤ Ω := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (ne_zero hz)),height,norm_mul,Complex.norm_div,
    norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΩ]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (half_pos hΩ).le).trans
  linarith only [mul_le_mul_of_nonneg_left ((inv_norm hz).trans (gt_one hz).le) hΩ.le]

theorem energy_norm (hΩ : 0 < Ω) (hz : z ∈ domain) (hi : |z.im| ≤ z.re) :
    ‖energy Ω z‖ ≤ 2*Ω*z.re := by
  have h₁ := norm_add_le (z.re:ℂ) (z.im * I)
  have hr : 1 < z.re := hz
  rw [re_add_im,norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hr)] at h₁
  rw [energy,norm_mul,Complex.norm_div,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΩ]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (half_pos hΩ).le).trans
  have ht : ‖z‖+‖z⁻¹‖ ≤ 4*z.re := by linarith [inv_norm hz]
  linarith only [mul_le_mul_of_nonneg_left ht hΩ.le]

theorem height_norm (hΩ : 0 < Ω) (hd : 1 < d) (t : ℝ) :
    ‖height Ω (path d t)‖ ≤ Ω*radius d t := by
  let z := path d t
  have hm : ‖z‖^2 = (radius d t)^2 + t^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,path_re,path_im,sq,sq]
  have hu := pow_le_pow_left₀ (norm_nonneg _) (inv_norm (inside hd t)) 2
  have hv : ‖z‖+‖z⁻¹‖ ≤ 2*radius d t := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (radius_nonneg _ _))
    change ‖z⁻¹‖^2 ≤ 1^2 at hu
    have hx : 1 ≤ d^2 := by nlinarith
    linarith only [hm,hu,hx,radius_sq d t,sq_nonneg (‖z‖-‖z⁻¹‖)]
  rw [height,norm_mul,Complex.norm_div,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΩ]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans hv)
    (half_pos hΩ).le).trans_eq (by ring)

end Bend

end BoundaryControl.Proof.Short
