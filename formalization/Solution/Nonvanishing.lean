module

public import Solution.Normalized

/-! Uniform estimates for the normalized multiplier. It stays away from zero past the auxiliary vertical line. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


structure Prepared (S : Finset ι) (w b : ι → ℝ) (h T d γ v : ℝ) : Prop
    extends Clearance S w h T d γ where
  low : h ≤ v
  highLine : v ≤ d
  small : Real.exp (T*v/h) * ‖packet S w h b‖ ≤ 1/8
  late : Real.exp (-γ*v/h) ≤ 1/16

namespace Prepared
variable (M : Prepared S w b h T d γ v)
include M

theorem vp : 0 < v := M.hh.trans_le M.low

theorem left (hz : z.re ≤ v) : ‖rational S w b h z - 1‖ ≤ 1/8 :=
  M.toClearance.left_estimate M.low M.highLine M.small hz

theorem right (hz : 0 ≤ z.re) : ‖rational S w b h (-z)‖ ≤ 2 :=
  rational_bound (M.left (by rw [Complex.neg_re]; linarith [M.vp]))

theorem line_ne (hz : 0 ≤ z.re) (hu : z.re ≤ v) :
    (∀ i ∈ S, (w i:ℂ) ≠ z) ∧ (∀ i ∈ S, (w i:ℂ) ≠ -z) := by
  constructor <;> intro i _ he
  · exact (hu.trans_lt (M.highLine.trans_lt (M.high i))).ne' (congrArg Complex.re he)
  have hv := congrArg Complex.re he
  rw [Complex.ofReal_re,Complex.neg_re] at hv
  linarith [M.pos i]

variable (A : Multiplier S w b h T)

theorem line (hz : 0 ≤ z.re) (hu : z.re ≤ v) :
    ‖A.U z - 1‖ ≤ 1/8 + 2*Real.exp (-γ*z.re/h) := by
  obtain ⟨h₁,h₂⟩ := M.line_ne hz hu
  rw [A.U_formula h₁ h₂,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add (M.left hu) ?_
  rw [norm_mul,norm_mul,damp_norm]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (M.right hz) (Real.exp_pos _).le)
    (M.toClearance.vertical hz (hu.trans M.highLine)) (norm_nonneg _) (by positivity)).trans_eq
  rw [mul_comm _ (2:ℝ),mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem exterior :
    ∀ᶠ z in infinity, 0 ≤ z.re → ‖A.U z-1‖ ≤ 1/8 + 4 * Real.exp (-z.re*(T/h)) := by
  have ht := (rational_limit S w b h).sub (tendsto_const_nhds (x := (1:ℂ)))
  rw [sub_self] at ht
  filter_upwards [ht.norm.eventually_le_const (show ‖(0:ℂ)‖ < 1/8 by norm_num),
    (reciprocal_limit S w).eventually_le_const (by norm_num : (1:ℝ) < 2),outside S w]
    with z hr hb hn hz
  rw [A.U_formula hn.1 hn.2,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add hr ?_
  rw [norm_mul,norm_mul,damp_norm]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (M.right hz) (Real.exp_pos _).le)
    hb (norm_nonneg _) (by positivity)).trans_eq
  ring

theorem upper (hz : 0 ≤ z.re) : ‖A.U z‖ ≤ 6 := by
  refine half_max (f := A.U) (g := fun z => -z.re) (by fun_prop)
    (fun z _ => A.U_entire z) ?_ ?_ (neg_nonpos.mpr hz)
  · intro y hy
    have he : y.re = 0 := neg_eq_zero.mp hy
    have hv := M.line A he.ge (he.trans_le M.vp.le)
    rw [he,mul_zero,zero_div,Real.exp_zero] at hv
    linarith [norm_le_norm_sub_add (A.U y) 1,norm_one (α := ℂ)]
  filter_upwards [M.exterior A] with y hy hy'
  have hu : Real.exp (-y.re*(T/h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hy' (div_pos M.hT M.hh).le)
  linarith [hy (neg_nonpos.mp hy'),norm_le_norm_sub_add (A.U y) 1,norm_one (α := ℂ)]

theorem close (hz : v ≤ z.re) : ‖A.U z-1‖ ≤ 1/2 := by
  refine half_max (f := fun z => A.U z - 1) (g := fun z => v-z.re) (by fun_prop)
    (fun z _ => (A.U_entire z).sub_const _) ?_ ?_ (sub_nonpos.mpr hz)
  · intro y hy
    have he : y.re = v := (sub_eq_zero.mp hy).symm
    have hv := M.line A (M.vp.le.trans_eq he.symm) he.le
    rw [he] at hv
    linarith [M.late]
  filter_upwards [M.exterior A] with y hy hy'
  have hv := sub_nonpos.mp hy'
  have ht : γ ≤ T := sub_nonneg.mp (le_trans
    (mul_nonneg M.hh.le (Finset.sum_nonneg fun i _ => div_nonneg
      (by norm_num) (sub_nonneg.mpr (M.high i).le))) M.bound)
  have hu : Real.exp (-y.re*(T/h)) ≤ 1/16 := by
    apply le_trans _ M.late
    rw [Real.exp_le_exp,← mul_div_assoc,neg_mul,neg_mul]
    apply div_le_div_of_nonneg_right _ M.hh.le
    exact neg_le_neg (by rw [mul_comm γ]; exact mul_le_mul hv ht M.hγ.le (M.vp.le.trans hv))
  linarith [hy (M.vp.le.trans hv)]

theorem lower (hz : v ≤ z.re) : 1/2 ≤ ‖A.U z‖ := by
  have hx := norm_le_norm_sub_add (1:ℂ) (A.U z)
  rw [norm_sub_rev,norm_one] at hx
  linarith [M.close A hz]

end Prepared

end BoundaryControl.Proof.Short
