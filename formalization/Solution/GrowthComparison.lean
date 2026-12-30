module

public import Solution.Growing

/-! Two-sided estimates for the variation of an amplitude along a real interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


/-- Multiplicative error, usable also at a vanishing amplitude. -/
structure Ratio (δ a b : ℝ) : Prop where
  left : a ≤ b * Real.exp δ
  right : b ≤ a * Real.exp δ

namespace Ratio

theorem symm (h : Ratio d x y) : Ratio d y x := ⟨h.right,h.left⟩

theorem trans (h : Ratio d x y) (j : Ratio r y z) : Ratio (d+r) x z := by
  constructor
  · rw [Real.exp_add,mul_comm (Real.exp d),← mul_assoc]
    exact h.left.trans (mul_le_mul_of_nonneg_right j.left (Real.exp_pos _).le)
  rw [Real.exp_add,← mul_assoc]
  exact j.right.trans (mul_le_mul_of_nonneg_right h.right (Real.exp_pos _).le)

theorem mono (h : Ratio d x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : d ≤ r) : Ratio r x y :=
  ⟨h.left.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hy),
    h.right.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hx)⟩

theorem mul (h : Ratio d x y) (ht : 0 ≤ t) : Ratio d (x*t) (y*t) := by
  constructor
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h.left ht
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h.right ht

theorem near (hd : 0 ≤ d) (hs : d ≤ 1/2) (hx : 0 ≤ x) (he : |y-x| ≤ d*x) :
    Ratio (2*d) x y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hy : x/2 ≤ y := by linarith [mul_le_mul_of_nonneg_right hs hx]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*d))
      (by linarith : 0 ≤ y))
    linarith [mul_le_mul_of_nonneg_right hy hd]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*d)) hx)
  linarith [mul_nonneg hd hx]

theorem squeeze {α : Type} {l : Filter α} {d a b : α → ℝ}
    (hr : ∀ᶠ t in l, Ratio (d t) (a t) (b t))
    (hd : Tendsto d l (𝓝 0)) (ha : Tendsto a l (𝓝 x)) : Tendsto b l (𝓝 x) := by
  have h₁ := ha.mul hd.neg.rexp
  have h₂ := ha.mul hd.rexp
  rw [neg_zero,Real.exp_zero,mul_one] at h₁
  rw [Real.exp_zero,mul_one] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ (hr.mono fun _ h => h.right)
  filter_upwards [hr] with t ht
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact ht.left

end Ratio

theorem increasing (hc : ContinuousOn u (Icc x y))
    (hd : ∀ t ∈ Ioo x y, ∃ r, HasDerivAt u r t ∧ 0 ≤ r) :
    MonotoneOn u (Icc x y) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hc
  · rw [interior_Icc]
    exact fun t ht => (hd _ ht).choose_spec.1.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t ht
  obtain ⟨r,hr,h⟩ := hd t ht
  rwa [hr.deriv]

theorem gronwall (hxy : x ≤ y) (hc : ContinuousOn u (Icc x y))
    (hv : ContinuousOn v (Icc x y))
    (hd : ∀ t ∈ Ioo x y, ∃ r s, HasDerivAt u r t ∧ HasDerivAt v s t ∧ r ≤ u t*s) :
    u y ≤ u x * Real.exp (v y-v x) := by
  have hm : MonotoneOn (fun t => -u t * Real.exp (-v t)) (Icc x y) := by
    apply increasing (hc.neg.mul hv.neg.rexp)
    intro t ht
    obtain ⟨r,s,hr,hs,hle⟩ := hd t ht
    exact ⟨_,hr.neg.mul hs.neg.exp,by
      simp only [Pi.neg_apply]
      linarith only [mul_le_mul_of_nonneg_right hle (Real.exp_pos (-v t)).le]⟩
  have he := hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  rw [Real.exp_sub,mul_div_assoc',le_div_iff₀ (Real.exp_pos _)]
  simpa only [Real.exp_neg,neg_mul,neg_le_neg_iff,← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)] using he

theorem growth_ratio (hxy : x ≤ y) (hc : ContinuousOn u (Icc x y))
    (hv : ContinuousOn v (Icc x y)) (hw : ContinuousOn w (Icc x y))
    (hd : ∀ t ∈ Ioo x y, ∃ r s z, HasDerivAt u r t ∧ HasDerivAt v s t ∧
      HasDerivAt w z t ∧ |r-u t*s| ≤ z*u t) :
    Ratio (w y-w x) (u x * Real.exp (v y-v x)) (u y) := by
  constructor
  · have hi := gronwall (u := -u) hxy hc.neg (hv.sub hw) (by
      intro t ht
      obtain ⟨r,s,z,hr,hs,hz,he⟩ := hd _ ht
      exact ⟨_,_,hr.neg,hs.sub hz,by simp only [Pi.neg_apply]; linarith [(abs_le.mp he).1]⟩)
    simp only [Pi.neg_apply,Pi.sub_apply,neg_mul,neg_le_neg_iff] at hi
    rw [show v y-w y-(v x-w x) = (v y-v x)-(w y-w x) by ring,
      Real.exp_sub,mul_div_assoc',div_le_iff₀ (Real.exp_pos _)] at hi
    exact hi
  rw [mul_assoc,← Real.exp_add,show v y-v x+(w y-w x) = v y+w y-(v x+w x) by ring]
  apply gronwall hxy hc (hv.add hw)
  intro t ht
  obtain ⟨r,s,z,hr,hs,hz,he⟩ := hd _ ht
  exact ⟨_,_,hr,hs.add hz,by linarith [(abs_le.mp he).2]⟩

end BoundaryControl.Proof.Turning
