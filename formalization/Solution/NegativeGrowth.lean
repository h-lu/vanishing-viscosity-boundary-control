module

public import Solution.Transfer

/-! Sharp exponential weights for the negative axis and for the state propagated from the right endpoint. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


theorem F_negative (ha : Negative L a) (hx : x ∈ Icc 0 L) : F a x = -P x a := by
  rw [F,P,integral_dx hx.1,← intervalIntegral.integral_div,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  intro t ht
  change a t / 2 = -p a t
  rw [p,abs_of_neg (ha t (Icc_subset_Icc le_rfl hx.2 ht)),neg_div,neg_neg]

theorem reflected_P (ha : ContinuousOn a (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    (∫ t in (0:ℝ)..L-x, p a (L-t)) = P L a - P x a := by
  rw [intervalIntegral.integral_comp_sub_left,sub_sub_cancel,sub_zero,P,P,
    integral_dx (hx.1.trans hx.2),integral_dx hx.1,eq_sub_iff_add_eq']
  exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (((cont_p ha).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    (((cont_p ha).mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)

namespace Band

variable (B : Band L a c 0)

include B in
theorem klower (he : 0 ≤ E) (x : ℝ) (hx : x ∈ Icc 0 L) :
    κ L a 0 ^2 ≤ V a x + E := by
  rw [κ,Real.sq_sqrt B.low.le]
  exact add_le_add (m_le B.ha.continuousOn hx) he

theorem real_speed {d w r : ℝ} (hh : 0 < h) (he : 0 ≤ E) (hx : x ∈ Icc 0 L)
    (hr : |r| ≤ B.N) (hw : |w| ≤ 2*d*root a E x + h*B.N) :
    |r|/(V a x + E) + (|w|/root a E x)/h ≤ B.beta + 2*d/h := by
  have hm := (m_le B.ha.continuousOn hx).trans (le_add_of_nonneg_right he)
  simpa only [beta,root,κ,add_zero] using speed_bound hh B.m_pos B.npos.le hm hr hw

theorem shift_bound {w : ℝ} (hh : 0 < h) (hx : x ∈ Icc 0 L) (hw : 0 ≤ w) :
    |w + h * W L a c x| ≤ w + h*B.N := by
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hw,abs_mul,abs_of_pos hh]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (B.W_bound _ hx) hh.le)

theorem forward_speed (hh : 0 < h) (he : 0 ≤ E) (hx : x ∈ Ioo 0 L) :
    ∃ r, HasDerivAt (fun t => V a t + E) r x ∧
    |r|/(V a x + E) + (|V a x+E+(Q L a c h x - -E)|/root a E x)/h ≤
    B.beta + 2*root a E x/h := by
  have ht := Ioo_subset_Icc_self hx
  refine ⟨_,(D_at ((V_smooth B.ha).of_le (by simp)) hx).add_const E,
    B.real_speed hh he ht (B.V_bound _ ht) ?_⟩
  have hp := (B.shifted he).trans_le (add_le_add_left (m_le B.ha.continuousOn ht) E)
  rw [mul_assoc 2,← sq,root,Real.sq_sqrt hp.le,
    show V a x+E+(Q L a c h x - -E) = 2*(V a x+E)+h*W L a c x by unfold Q; ring]
  exact B.shift_bound hh ht (by positivity)

theorem backward_speed (hh : 0 < h) (he : 0 ≤ E) (hx : x ∈ Ioo 0 L) :
    ∃ r, HasDerivAt (fun t => V a (L-t)+E) r x ∧
    |r|/(V a (L-x) + E) + (|V a (L-x)+E+(Q L a c h (L-x) - E)|/root a E (L-x))/h ≤
    B.beta + 2*p a (L-x)/h := by
  have ht := Ioo_subset_Icc_self (rev_in hx)
  have hd := ((D_at ((V_smooth B.ha).of_le (by simp)) (rev_in hx)).add_const E).comp x
    ((hasDerivAt_id' x).const_sub L)
  refine ⟨_,hd,B.real_speed hh he ht ?_ ?_⟩
  · simpa only [mul_neg_one,abs_neg] using! B.V_bound _ ht
  have hp : p a (L-x) ≤ root a E (L-x) := by
    rw [← root_zero a (L-x)]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl he)
  rw [show V a (L-x)+E+(Q L a c h (L-x) - E) =
    2*V a (L-x)+h*W L a c (L-x) by unfold Q; ring]
  apply (B.shift_bound hh ht (show 0 ≤ 2*V a (L-x) by unfold V; positivity)).trans
  rw [V,sq,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num)
    (p_nonneg _ _))) le_rfl

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


theorem det_upper (he : 0 ≤ E) :
    G.H.y (-E) L ≤ G.B.pref * Real.exp (A L a E/h) := by
  have hh := (G.H.flow (-E)).transfer G.B.hL G.hh (G.H.y_zero _) G.B.κ_pos
    G.B.beta_pos.le ((cont_V G.B.ha.continuousOn).add continuousOn_const)
    (G.B.klower he) (root_smooth G.B.ha (G.B.shifted he)).continuousOn
    (fun _ ht => G.B.forward_speed G.hh he ht) (right_mem_Icc.mpr G.B.hL.le)
  rw [abs_of_pos (G.y_pos he),G.H.vel_zero,abs_one,mul_one,← integral_dx G.B.hL.le] at hh
  exact hh

theorem gauged_upper (ha : Negative L a) (i : Level L a c h) (hx : x ∈ Icc 0 L) :
    |gauge a h x * i.φ x| ≤ G.B.pref * Real.exp (P L a/h) * |i.rightFlux| := by
  have he := (G.positive i).le
  have h₀ : -i.φ (L-0) = 0 := by rw [sub_zero,i.right,neg_zero]
  have ht := (i.flow G.H).rev.transfer G.B.hL G.hh h₀ G.B.κ_pos G.B.beta_pos.le
    ((rev_cont (cont_V G.B.ha.continuousOn)).add continuousOn_const)
    (fun _ ht => G.B.klower he _ (rev_mem ht)) (rev_cont (cont_p G.B.ha.continuousOn))
    (fun _ ht => G.B.backward_speed G.hh he ht) (rev_mem hx)
  rw [sub_sub_cancel,abs_neg,sub_zero,reflected_P G.B.ha.continuousOn hx] at ht
  rw [gauge,abs_mul,abs_of_pos (Real.exp_pos _),F_negative ha hx,neg_neg]
  apply (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc, mul_left_comm (Real.exp _) (Real.exp _ / _),← Real.exp_add,← add_div,
    add_sub_cancel,Level.rightFlux]
  rfl

end Gapped

end BoundaryControl.Proof.Spectrum
