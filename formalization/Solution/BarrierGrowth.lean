module

public import Solution.EdgeShallow

/-! Explicit growth through a terminal interval with a positive lower bound on the potential. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


theorem lower_cone (U : Flow L h q u w) (hl : 0 < L) (hh : 0 < h)
    (hu : u 0 = 0) (hw : w 0 = 1) (hq : ∀ t ∈ Icc 0 L, k^2 ≤ q t)
    (hx : x ∈ Icc 0 L) : k*u x ≤ w x := by
  let e t := k*u t-w t
  have hn (t) (ht : t ∈ Icc 0 L) := (sq_nonneg _).trans (hq t ht)
  have hc : ContinuousOn e (Icc 0 L) := (continuousOn_const.mul U.uc).sub U.vc
  have hd (t) (ht : t ∈ Ioo 0 L) : ∃ r, HasDerivAt e r t ∧ r ≤ (-k/h)*e t := by
    refine ⟨_,((U.du _ ht).const_mul k).sub (U.dv _ ht),?_⟩
    have hj := Ioo_subset_Icc_self ht
    unfold e
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (hq t hj) (U.nonneg hh hu hw hn hj)]
  have hi := integral_gronwall hl hc (b := fun _ => -k/h) continuousOn_const hd hx
  have he : e 0 ≤ 0 := by simp [e,hu,hw]
  exact sub_nonpos.mp (hi.trans (mul_nonpos_of_nonpos_of_nonneg he (Real.exp_pos _).le))

theorem lower_growth (U : Flow L h q u w) (hl : 0 < L) (hh : 0 < h)
    (hu : u 0 = 0) (hw : w 0 = 1) (hq : ∀ t ∈ Icc 0 L, k^2 ≤ q t)
    (hy : y ∈ Icc 0 L) (hx : x ∈ Icc y L) :
    y/h * Real.exp (k*(x-y)/h) ≤ u x := by
  let e t := u t*Real.exp (-(k*t/h))
  have hc : ContinuousOn e (Icc 0 L) := U.uc.mul (by fun_prop)
  have hm : MonotoneOn e (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
      w t/h * Real.exp (-(k*t/h)) + u t * (Real.exp (-(k*t/h)) * -(k*1/h))) (convex_Icc ..) hc
    · rw [interior_Icc]
      intro t ht
      exact ((U.du _ ht).mul ((((hasDerivAt_id' t).const_mul k).div_const h).neg.exp)).hasDerivWithinAt
    rw [interior_Icc]
    intro t ht
    have hk := lower_cone U hl hh hu hw hq (Ioo_subset_Icc_self ht)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hk (Real.exp_pos (-(k*t/h))).le]
  have h₁ := U.linear_lower hh hu hw (fun t ht => (sq_nonneg _).trans (hq t ht)) hy
  have h₂ := hm hy ⟨hy.1.trans hx.1,hx.2⟩ hx.1
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans h₂
  rw [show k*(x-y)/h = -(k*y/h) - -(k*x/h) by ring,Real.exp_sub,← mul_div_assoc,
    div_le_iff₀ (Real.exp_pos _)]
  exact h₃

end BoundaryControl.Proof.Endpoint.Edge
