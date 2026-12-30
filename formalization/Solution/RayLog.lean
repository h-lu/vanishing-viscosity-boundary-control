module

public import Solution.UniformTrace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The loss along a diagonal ray is bounded below by a second difference of real resolvents. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum


variable {A E d y b : ℝ}

private theorem gains {f : ℝ → ℝ} (hy : 0 ≤ y)
    (hf : ∀ x ∈ Icc 0 y, ∃ r, HasDerivAt f r x ∧ 0 ≤ r) : f 0 ≤ f y := by
  have hm : MonotoneOn f (Icc 0 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    · exact fun x hx => (hf x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (hf x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨r,hr,h⟩ := hf x (interior_subset hx)
      rwa [hr.deriv]
  exact hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy

theorem base_log_upper (hd : 0 ≤ d) (he : d < E) :
    Real.log (E+d) - Real.log (E-d) ≤ d * ((E+d)⁻¹ + (E-d)⁻¹) := by
  have hp := hd.trans_lt he
  let f := fun x => x * ((E+x)⁻¹ + (E-x)⁻¹) - (Real.log (E+x) - Real.log (E-x))
  have h : f 0 ≤ f d := by
    apply gains hd
    intro x hx
    have hx₁ := hx.1
    have hs := sub_pos.mpr (hx.2.trans_lt he)
    have ha : 0 < E+x := by positivity
    have d₁ := (hasDerivAt_id' x).const_add E
    have d₂ := (hasDerivAt_id' x).const_sub E
    refine ⟨_,((hasDerivAt_id' x).mul ((d₁.inv ha.ne').add (d₂.inv hs.ne'))).sub
      ((d₁.log ha.ne').sub (d₂.log hs.ne')),?_⟩
    simp only [one_mul, neg_neg, one_div, neg_div,Pi.add_apply,Pi.inv_apply]
    have hle : 1 / (E + x)^2 ≤ 1 / (E - x)^2 := by
      gcongr
      linarith
    rw [one_div,one_div] at hle
    linarith [mul_le_mul_of_nonneg_left hle hx₁]
  simpa [f,sub_nonneg] using h

private theorem log_plus (ha : 0 < A) (hy : 0 ≤ y) :
    Real.log ((A+y)^2+y^2) ≤ 2*Real.log A + 2*y/A := by
  let f := fun x => 2*x/A - Real.log ((A+x)^2+x^2)
  have h : f 0 ≤ f y := by
    apply gains hy
    intro x hx
    have hx₁ := hx.1
    have hs : 0 < (A+x)^2+x^2 := by positivity
    have d₁ := hasDerivAt_id' x
    refine ⟨_,((d₁.const_mul 2).div_const A).sub
      ((((d₁.const_add A).pow 2).add (d₁.pow 2)).log hs.ne'),?_⟩
    norm_num
    field_simp
    nlinarith [sq_nonneg x]
  simp [f,Real.log_pow] at h
  linarith

private theorem log_minus (ha : 0 < A) (hb : A ≤ E) (hy : 0 ≤ y) :
    2*Real.log A - 2*y/A + (4/3)*y^3/(E*(E+y)*(E+2*y)) ≤ Real.log ((A-y)^2+y^2) := by
  have he := ha.trans_le hb
  let D := E*(E+y)*(E+2*y)
  let f := fun x => Real.log ((A-x)^2+x^2) + 2*x/A - (4/3)*x^3/D
  have h : f 0 ≤ f y := by
    apply gains hy
    intro x hx
    have hx₁ := hx.1
    have hs : 0 < (A-x)^2+x^2 := by nlinarith [sq_pos_of_pos ha,sq_nonneg (A-2*x)]
    have d₁ := hasDerivAt_id' x
    refine ⟨_,(((((d₁.const_sub A).pow 2).add (d₁.pow 2)).log hs.ne').add
      ((d₁.const_mul 2).div_const A)).sub (((d₁.pow 3).const_mul (4/3)).div_const D),?_⟩
    have hu : (A-x)^2+x^2 ≤ (E+y)*(E+2*y) := by
      calc
        _ ≤ (A+x)*(A+2*x) := by nlinarith
        _ ≤ _ := by gcongr <;> exact hx.2
    have hv : A*((A-x)^2+x^2) ≤ D := by
      rw [show D = E*((E+y)*(E+2*y)) by unfold D; ring]
      gcongr
    norm_num
    have hD : 0 < D := by unfold D; positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg x)]
  unfold f D at h
  simp only [sub_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    add_zero,Real.log_pow,Nat.cast_ofNat,mul_zero,zero_div] at h
  linarith


/-- Either oblique side of the spectral contour, parametrized by y. -/
structure Ray (d y : ℝ) (z : ℂ) : Prop where
  hd : 0 < d
  hy : 0 ≤ y
  re : z.re = d + y
  im : |z.im| = y

def gain (E : ℝ) (z : ℂ) := Real.log ‖(E:ℂ)+z‖ - Real.log ‖(E:ℂ)-z‖

namespace Ray

variable {z : ℂ} (r : Ray d y z)
include r

theorem re_pos : 0 < z.re := r.re.symm ▸ add_pos_of_pos_of_nonneg r.hd r.hy

theorem ne (he : d < E) : (E:ℂ) ≠ z := by
  intro h
  obtain ⟨_,_,h₁,h₂⟩ := r
  rw [← h, Complex.ofReal_im,abs_zero] at h₂
  rw [← h,Complex.ofReal_re] at h₁
  linarith

theorem plus_sq (E : ℝ) : ‖(E:ℂ)+z‖^2 = ((E+d)+y)^2+y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_add,r.re,← sq,← sq_abs z.im,r.im]
  ring

theorem minus_sq (E : ℝ) : ‖(E:ℂ)-z‖^2 = ((E-d)-y)^2+y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_sub,r.re,← sq,neg_sq,← sq_abs z.im,r.im]
  ring

theorem gain_nonneg (he : d < E) : 0 ≤ gain E z := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (r.ne he)))
  have hd := r.hd
  have hy := r.hy
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [r.plus_sq,r.minus_sq]
  nlinarith

theorem gain_le (he : d < E) :
    gain E z ≤ (d+y)*((E+d)⁻¹+(E-d)⁻¹) -
      y/3*(E⁻¹-2*(E+y)⁻¹+(E+2*y)⁻¹) := by
  have hd := r.hd
  have hy := r.hy
  have hp := hd.trans he
  have h₁ := log_plus (show 0 < E+d by positivity) hy
  have h₂ := log_minus (sub_pos.mpr he) (sub_le_self E hd.le) hy
  rw [← r.plus_sq,Real.log_pow,Nat.cast_ofNat] at h₁
  rw [← r.minus_sq,Real.log_pow,Nat.cast_ofNat] at h₂
  have ht : (4/3)*y^3/(E*(E+y)*(E+2*y)) = 2 * (y/3*(E⁻¹-2*(E+y)⁻¹+(E+2*y)⁻¹)) := by
    field_simp
    ring
  rw [ht,div_eq_mul_inv (2*y)] at h₂
  rw [div_eq_mul_inv (2*y)] at h₁
  unfold gain
  linarith [base_log_upper hd.le he]

end Ray

end BoundaryControl.Proof.Spectrum
