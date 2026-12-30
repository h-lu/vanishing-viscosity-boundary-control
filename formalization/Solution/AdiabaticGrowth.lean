module

public import Solution.AdiabaticSegment

/-! Transfer from a Dirichlet edge on a forbidden interval, with a two-sided first-order error. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


theorem forbidden (S : Segment x y 1 q w u v) {g : ℝ → ℝ} (C : Control x y d q w g)
    (hu : ∀ t ∈ Icc x y, 0 ≤ u t) (hv : ∀ t ∈ Icc x y, 0 ≤ v t) :
    Ratio (2*d+(g y-g x)+2*d)
      (grow (q x) (u x) (v x)*Real.exp (∫ t in x..y, Real.sqrt (q t)))
      (grow (q y) (u y) (v y)) := by
  let F t := growing (position (q t) (u t)) (velocity (q t) (v t)) (beta (q t) (w t))
  have hp (t : ℝ) (ht : t ∈ Icc x y) : 0 ≤ position (q t) (u t) :=
    mul_nonneg (Real.sqrt_nonneg _) (hu _ ht)
  have hk (t : ℝ) (ht : t ∈ Icc x y) : 0 ≤ velocity (q t) (v t) :=
    div_nonneg (hv _ ht) (Real.sqrt_nonneg _)
  have hb (t : ℝ) (ht : t ∈ Icc x y) : |beta (q t) (w t)| ≤ 1 :=
    (C.bound _ ht).trans (C.small.trans (by norm_num))
  have near (t : ℝ) (ht : t ∈ Icc x y) : Ratio (2*d) (grow (q t) (u t) (v t)) (F t) := by
    have hz := add_nonneg (hp _ ht) (hk _ ht)
    apply Ratio.near C.nonneg C.small hz
    exact (growing_error (hp _ ht) (hk _ ht) (hb _ ht)
      (le_refl (|(0:ℝ)| + |(0:ℝ)*beta (q t) (w t)|))).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [C.bound _ ht,C.nonneg]) hz)
  have hf : ContinuousOn F (Icc x y) :=
    (S.pc.add S.kc).add ((S.bc.div_const 2).mul (S.pc.sub S.kc))
  let P t := ∫ z in x..t, Real.sqrt (q z)
  have hc : ContinuousOn P (Icc x y) := by
    have hi := S.qc.sqrt.intervalIntegrable_of_Icc (μ := volume) S.le
    simpa only [uIcc_of_le S.le] using
      intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc (a := x) (b := y))
  have hr := growth_ratio S.le hf hc C.cont (by
    intro t ht
    obtain ⟨f,r,hf',hr,he⟩ := C.rate t ht
    have ht' := Ioo_subset_Icc_self ht
    have hq := S.pos _ ht'
    have hi := (S.qc.sqrt.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc
      (μ := volume) ht.1.le
    have hj := S.qc.sqrt.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hd : HasDerivAt P (Real.sqrt (q t)) t :=
      intervalIntegral.integral_hasDerivAt_right hi
        ⟨_,Icc_mem_nhds ht.1 ht.2,S.qc.sqrt.aestronglyMeasurable measurableSet_Icc⟩ hj
    obtain ⟨hua,hva⟩ := balanced_deriv hq (S.dq t ht) (S.du t ht) (S.dv t ht)
    refine ⟨_,_,_,growing_deriv (beta_deriv hq (S.dq _ ht) hf')
      (div_mul_cancel₀ _ (Real.sqrt_pos_of_pos hq).ne') hua hva,hd,hr,?_⟩
    unfold F
    rw [add_sub_cancel_left]
    apply (growing_error (hp _ ht') (hk _ ht') (hb _ ht') ?_).2
    linarith only [he,abs_nonneg (betaD (q t) (w t) f),
      abs_nonneg (theta (q t) (w t)*beta (q t) (w t))])
  rw [show P x = 0 from intervalIntegral.integral_same,sub_zero] at hr
  exact (((near x (left_mem_Icc.mpr S.le)).mul (Real.exp_pos _).le).trans hr).trans
    (near y (right_mem_Icc.mpr S.le)).symm

end BoundaryControl.Proof.Turning
