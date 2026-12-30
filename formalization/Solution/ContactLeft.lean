module

public import Solution.ContactIntegral

/-! An attaining energy strictly below the terminal potential cannot turn at the controlled endpoint. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}


theorem algebra_left {p u v : ℝ} (he : 0 < E) (hp : 0 < p) (hu : 0 < u) (hv : 0 < v)
    (hu' : u^2 = p^2-E) (hv' : v^2 = p^2+E) :
    p+(v-2*u) < E*(1/(2*v)+1/u) := by
  have h₁ : u < p := by nlinarith
  have h₂ : p < v := by nlinarith
  have h₃ : v-p ≤ p-u := by
    have hj : u*v ≤ p^2 := by
      apply le_of_sq_le_sq _ (sq_nonneg p)
      rw [mul_pow,hu',hv']
      nlinarith [sq_nonneg E]
    nlinarith
  have hw : (v-p)^2/(2*v) < (p-u)^2/u :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr h₂.le) h₃ 2) (by positivity))
      (div_lt_div_of_pos_left (sq_pos_of_pos (sub_pos.mpr h₁)) hu (by linarith))
  have hx : E*(1/(2*v)+1/u)-(p+(v-2*u)) =
      (p-u)^2/u-(v-p)^2/(2*v) := by
    field_simp
    linear_combination 2*v*hu' - u*hv'
  linarith

theorem left_strict (he : 0 < E) (hx : E < V a x) :
    p a x+phase a E x < E*travel a E x := by
  have hp : 0 < p a x := lt_of_le_of_ne (p_nonneg a x) (by
    intro h
    rw [V,← h] at hx
    linarith)
  exact algebra_left he hp (Real.sqrt_pos_of_pos (sub_pos.mpr hx))
    (Real.sqrt_pos_of_pos (add_pos (he.trans hx) he)) (Real.sq_sqrt (sub_nonneg.mpr hx.le))
    (Real.sq_sqrt (add_pos (he.trans hx) he).le)

theorem integral_strict (hL : 0 < L) (hu : Integrable u (dx L)) (hw : Integrable w (dx L))
    (he : ∀ x ∈ Ioo 0 L, u x < w x) :
    (∫ x, u x ∂dx L) < (∫ x, w x ∂dx L) := by
  have hi := hw.sub hu
  have hn : 0 ≤ᵐ[dx L] w-u := (ae_Ioo L).mono fun x hx => sub_nonneg.mpr (he x hx).le
  have hp : 0 < dx L (Function.support (w-u)) := by
    have hs : Ioo 0 L ⊆ Function.support (w-u) :=
      fun x hx => (sub_pos.mpr (he x hx)).ne'
    rw [dx,Measure.restrict_apply' measurableSet_Ioo,inter_eq_right.mpr hs,Real.volume_Ioo,
      sub_zero]
    exact ENNReal.ofReal_pos.mpr hL
  simpa only [Pi.sub_apply,integral_sub hw hu,sub_pos] using
    (integral_pos_iff_support_of_nonneg_ae hn hi).mpr hp

theorem contact_left (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (he : E ∈ Z L a) (hv : E < V a L) : 0 < lastAllowed L a E := by
  have hb := (allowed_greatest hL ha he.1.1).1.1
  refine lt_of_le_of_ne hb.1 fun h => ?_
  obtain ⟨hi,ht⟩ := contact_integral hL ha hm he hv h
  have hi' : Integrable (travel a E) (dx L) := hi
  have hu := integrable_dx (cont_p ha)
  have hp := integrable_dx (phase_cont ha E)
  have hh := hm.trans_le he.1.1
  have hr := integral_strict hL (hu.add hp) (hi'.const_mul E) (fun x hx =>
    left_strict hh (past hL ha he.1.1 h (Ioo_subset_Ioc_self hx)))
  have hg := he.2
  have h₁ := integrable_dx (((cont_V ha).add (continuousOn_const (c := E))).sqrt)
  have h₂ := integrable_dx (((cont_V ha).sub (continuousOn_const (c := E))).sqrt)
  simp only [Pi.add_apply,Pi.sub_apply] at hr h₁ h₂
  rw [integral_add hu hp,integral_const_mul] at hr
  unfold phase at hr
  rw [integral_sub h₁ (h₂.const_mul 2),integral_const_mul] at hr
  rw [G,P,A,d,← h,← integral_dx hL.le] at hg
  change (∫ x, travel a E x ∂dx L) ≤ _ at ht
  linarith only [hr,hg,mul_le_mul_of_nonneg_left ht hh.le]

end BoundaryControl.Proof.Endpoint
