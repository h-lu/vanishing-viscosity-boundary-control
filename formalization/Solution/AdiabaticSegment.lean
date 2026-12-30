module

public import Solution.AdiabaticForm

/-! Comparison of the uncorrected amplitudes at the two ends of a regular interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


structure Segment (x y s : ℝ) (q w u v : ℝ → ℝ) : Prop where
  le : x ≤ y
  qc : ContinuousOn q (Icc x y)
  wc : ContinuousOn w (Icc x y)
  uc : ContinuousOn u (Icc x y)
  vc : ContinuousOn v (Icc x y)
  pos : ∀ t ∈ Icc x y, 0 < q t
  dq : ∀ t ∈ Ioo x y, HasDerivAt q (w t) t
  du : ∀ t ∈ Ioo x y, HasDerivAt u (v t) t
  dv : ∀ t ∈ Ioo x y, HasDerivAt v (s*q t*u t) t

structure Control (x y d : ℝ) (q w g : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ d
  small : d ≤ 1/2
  cont : ContinuousOn g (Icc x y)
  bound : ∀ t ∈ Icc x y, |beta (q t) (w t)| ≤ d
  rate : ∀ t ∈ Ioo x y, ∃ f r, HasDerivAt w f t ∧ HasDerivAt g r t ∧
    2*(|betaD (q t) (w t) f|+|theta (q t) (w t)*beta (q t) (w t)|) ≤ r

def grow (k x y : ℝ) := position k x + velocity k y
def action (k x y : ℝ) := (y^2+k*x^2)/Real.sqrt k

theorem action_eq (hk : 0 < k) (x y : ℝ) :
    action k x y = (position k x)^2 + (velocity k y)^2 := by
  have hp := Real.sqrt_pos_of_pos hk
  rw [action,position,velocity,div_pow,mul_pow,Real.sq_sqrt hp.le]
  field_simp
  rw [Real.sq_sqrt hk.le]
  ring

namespace Segment

variable (S : Segment x y s q w u v) {g : ℝ → ℝ}
include S

theorem pc : ContinuousOn (fun t => position (q t) (u t)) (Icc x y) :=
  S.qc.sqrt.sqrt.mul S.uc

theorem kc : ContinuousOn (fun t => velocity (q t) (v t)) (Icc x y) :=
  S.vc.div S.qc.sqrt.sqrt (fun _ ht => (Real.sqrt_pos_of_pos
    (Real.sqrt_pos_of_pos (S.pos _ ht))).ne')

theorem bc : ContinuousOn (fun t => beta (q t) (w t)) (Icc x y) :=
  (S.wc.div (continuousOn_const.mul S.qc) (fun _ ht =>
    (mul_pos (by norm_num) (S.pos _ ht)).ne')).div S.qc.sqrt
      (fun _ ht => (Real.sqrt_pos_of_pos (S.pos _ ht)).ne')

end Segment

theorem allowed (S : Segment x y (-1) q w u v) {g : ℝ → ℝ} (C : Control x y d q w g) :
    Ratio (2*d+(g y-g x)+2*d) (action (q x) (u x) (v x)) (action (q y) (u y) (v y)) := by
  let F t := rotating (position (q t) (u t)) (velocity (q t) (v t)) (beta (q t) (w t))
  have near (t : ℝ) (ht : t ∈ Icc x y) : Ratio (2*d) (action (q t) (u t) (v t)) (F t) := by
    rw [action_eq (S.pos _ ht)]
    apply Ratio.near C.nonneg C.small (by positivity)
    exact (rotating_error ((C.bound t ht).trans C.small) (le_refl |(0:ℝ)|)).1.trans
      (mul_le_mul_of_nonneg_right (C.bound t ht) (by positivity))
  have hf : ContinuousOn F (Icc x y) :=
    ((S.pc.pow 2).add (S.kc.pow 2)).add ((continuousOn_const.mul S.bc).mul (S.pc.mul S.kc))
  have hr : Ratio (g y-g x) (F x * Real.exp ((0:ℝ)-0)) (F y) := by
    apply growth_ratio S.le hf (v := fun _ => 0) continuousOn_const C.cont
    intro t ht
    obtain ⟨f,r,hf',hr,he⟩ := C.rate t ht
    have ht' := Ioo_subset_Icc_self ht
    have hk := S.pos _ ht'
    obtain ⟨hu,hv⟩ := balanced_deriv hk (S.dq t ht) (S.du t ht) (S.dv t ht)
    refine ⟨_,_,_,rotating_deriv (beta_deriv hk (S.dq _ ht) hf')
      (div_mul_cancel₀ _ (Real.sqrt_pos_of_pos hk).ne') hu hv,hasDerivAt_const _ _,hr,?_⟩
    rw [mul_zero,sub_zero]
    refine (rotating_error ((C.bound t ht').trans C.small)
      (show |betaD (q t) (w t) f| ≤ r/2 from ?_)).2.trans_eq ?_
    · linarith only [he,abs_nonneg (theta (q t) (w t)*beta (q t) (w t))]
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [sub_self,Real.exp_zero,mul_one] at hr
  exact ((near x (left_mem_Icc.mpr S.le)).trans hr).trans (near y (right_mem_Icc.mpr S.le)).symm

end BoundaryControl.Proof.Turning
