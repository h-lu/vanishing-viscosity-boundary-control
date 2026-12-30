module

public import Solution.Radius

/-! Cancellation of the determinant modulus by the shifted product on the whole imaginary axis. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


theorem log_ratio_lower (hv : 0 ≤ v) (he : v < E) :
    2*v/E ≤ Real.log (E+v) - Real.log (E-v) := by
  let f := fun x => Real.log (E+x) - Real.log (E-x) - 2*x/E
  have hp := hv.trans_lt he
  have hd (x : ℝ) (hx : x ∈ Icc 0 v) :
      ∃ r, HasDerivAt f r x ∧ 0 ≤ r := by
    have h₁ : 0 < E+x := by linarith [hx.1]
    have h₂ : 0 < E-x := by linarith [hx.2]
    have hi := hasDerivAt_id' x
    refine ⟨_,(((hi.const_add E).log h₁.ne').sub
      ((hi.const_sub E).log h₂.ne')).sub ((hi.const_mul 2).div_const E),?_⟩
    norm_num
    field_simp
    nlinarith [sq_nonneg x]
  have hm : MonotoneOn f (Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
    · exact fun x hx => (hd x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨r,hr,hr'⟩ := hd x (interior_subset hx)
    rwa [hr.deriv]
  simpa [f,sub_nonneg,hv] using hm (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv)

theorem axis_ratio {q : ℂ} (hq : 0 ≤ q.re) (he : q.re < E)
    (hp : q.re = 0 ∨ q.im = 0) :
    ‖(E:ℂ)-q‖ ≤ Real.exp (-(2/E)*q.re) * ‖(E:ℂ)+q‖ := by
  rcases hp with hv|hv
  · simp only [hv,mul_zero,Real.exp_zero,one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [Complex.sq_norm,Complex.normSq_apply,hv]
  have hr : q = ↑q.re := Complex.ext rfl (by simp [hv])
  have ht := Real.exp_le_exp.mpr (neg_le_neg (log_ratio_lower hq he))
  have hs : 0 < E-q.re := sub_pos.mpr he
  have ha : 0 < E+q.re := by linarith
  rw [neg_sub,Real.exp_sub,Real.exp_log hs,Real.exp_log ha,
    div_le_iff₀ ha,show -(2*q.re/E) = -(2/E)*q.re by ring] at ht
  conv_lhs => rw [hr]
  conv_rhs => rhs; rw [hr]
  rwa [← Complex.ofReal_sub,← Complex.ofReal_add,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos ha]

theorem axis_cancel (hΩ : 0 < Ω) (he : ∀ i, 0 < w i) (hz : z.re = 0) :
    ‖den S w z‖ ≤ Real.exp (-(∑ i ∈ S, 2/(radius Ω (w i)))*(radial Ω z).re/2) *
      ‖den S (radius Ω ∘ w) (-(radial Ω z))‖ := by
  obtain ⟨hq,hq'⟩ := radial_axis hΩ hz
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves,← Finset.sum_neg_distrib,
    Finset.sum_mul,Real.exp_sum,den,den,norm_prod,norm_prod,← Finset.prod_pow,← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => ?_)
  rw [radial_axis_norm Ω _ hz,Function.comp_apply,sub_neg_eq_add,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (axis_ratio (radial_re _ _) (hq.trans_lt (shift_lt_radius (he i) _)) hq') (norm_nonneg _)

theorem outside_den (hΩ : 0 < Ω) (he : ∀ i, 0 < w i) (S : Finset ι) (z : ℂ) :
    ‖den S w z‖ ≤ 3^S.card * ‖den S (radius Ω ∘ w) (-(radial Ω z))‖ := by
  rw [den,den,norm_prod,norm_prod,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  rw [sub_neg_eq_add]
  exact radial_factor hΩ (he i) z

end BoundaryControl.Proof.Short
