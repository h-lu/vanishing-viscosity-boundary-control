module

public import Solution.Bulk

/-! Change of unknown for the Carleman inequality, always on a nonsingular truncated cylinder. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Carleman.Weight


variable {L T U h t x : ℝ} {J : Jet} (W : Weight L T h)

def logT (z : Plane) := W.D - W.k * W.r z.1^2 * phase L z.2
def logX (z : Plane) := -(W.r z.1 * grad L z.2)
def mix (z : Plane) := -(W.k * W.r z.1^2 * grad L z.2)

theorem w_t (ht : t < T) (x : ℝ) :
    HasDerivAt (fun s => W.w (s,x)) (W.w (t,x) * W.logT (t,x)) t := by
  have hd := ((((hasDerivAt_id' t).const_sub T).const_mul (-W.D)).sub
    ((W.r_deriv ht).mul_const (phase L x))).exp
  convert hd using 1 <;> try rfl
  simp only [logT, w, Pi.sub_apply, mul_neg, neg_neg, mul_one]

theorem w_x (t x : ℝ) :
    HasDerivAt (fun s => W.w (t,s)) (W.w (t,x) * W.logX (t,x)) x :=
  (((phase_deriv L x).const_mul (W.r t)).const_sub (-W.D*(T-t))).exp

theorem logT_x (t x : ℝ) :
    HasDerivAt (fun s => W.logT (t,s)) (W.mix (t,x)) x :=
  ((phase_deriv L x).const_mul (W.k * W.r t^2)).const_sub W.D

theorem logX_t (ht : t < T) (x : ℝ) :
    HasDerivAt (fun s => W.logX (s,x)) (W.mix (t,x)) t :=
  ((W.r_deriv ht).mul_const (grad L x)).neg

theorem logX_x (t x : ℝ) :
    HasDerivAt (fun s => W.logX (t,s)) (W.r t) x := by
  convert ((grad_deriv L x).const_mul (W.r t)).neg using 1 <;> try rfl
  ring

def weighted (J : Jet) : Jet where
  u := fun z => W.w z * J.u z
  t := fun z => W.w z * (J.t z + W.logT z * J.u z)
  x := fun z => W.w z * (J.x z + W.logX z * J.u z)
  xx := fun z => W.w z * (J.xx z + 2 * W.logX z * J.x z +
    (W.logX z ^ 2 + W.r z.1) * J.u z)
  tx := fun z => W.w z * (J.tx z + W.logX z * J.t z + W.logT z * J.x z +
    (W.logX z * W.logT z + W.mix z) * J.u z)

theorem logT_cont (hU : U < T) : ContinuousOn W.logT (box L U) := by
  have hr := W.r_cont hU
  unfold logT phase
  fun_prop

theorem logX_cont (hU : U < T) : ContinuousOn W.logX (box L U) := by
  have hr := W.r_cont hU
  unfold logX grad
  fun_prop

theorem mix_cont (hU : U < T) : ContinuousOn W.mix (box L U) := by
  have hr := W.r_cont hU
  unfold mix grad
  fun_prop

theorem weighted_regular (hU : U < T) (hr : Regular L T J) :
    Regular L U (W.weighted J) := by
  have hw := W.w_cont hU
  have ht := W.logT_cont hU
  have hx := W.logX_cont hU
  have hm := W.mix_cont hU
  have hc := W.r_cont hU
  have hsub : box L U ⊆ box L T := box_mono hU.le
  have hs : Icc 0 U ⊆ Icc 0 T := Icc_subset_Icc le_rfl hU.le
  have cu := hr.u.mono hsub
  have ct := hr.t.mono hsub
  have cx := hr.x.mono hsub
  have cxx := hr.xx.mono hsub
  have ctx := hr.tx.mono hsub
  constructor
  · exact hw.mul cu
  · exact hw.mul (ct.add (ht.mul cu))
  · exact hw.mul (cx.add (hx.mul cu))
  · exact hw.mul ((cxx.add ((continuousOn_const.mul hx).mul cx)).add
      (((hx.pow 2).add hc).mul cu))
  · exact hw.mul (((ctx.add (hx.mul ct)).add (ht.mul cx)).add (((hx.mul ht).add hm).mul cu))
  · intro z hz
    have hd := (W.w_t (hz.1.2.trans_lt hU) z.2).hasDerivWithinAt.mul ((hr.dt z (hsub hz)).mono hs)
    convert hd using 1 <;> try rfl
    dsimp only [weighted]
    ring
  · intro z hz
    have hd := (W.w_x z.1 z.2).hasDerivWithinAt.mul (hr.dx z (hsub hz))
    convert hd using 1 <;> try rfl
    dsimp only [weighted]
    ring
  · intro z hz
    have hd := (W.w_x z.1 z.2).hasDerivWithinAt.mul
      ((hr.dxx z (hsub hz)).add (((W.logX_x z.1 z.2).hasDerivWithinAt).mul (hr.dx z (hsub hz))))
    convert hd using 1 <;> try rfl
    simp only [weighted, Pi.add_apply, Pi.mul_apply]
    ring
  · intro z hz
    have htz := hz.1.2.trans_lt hU
    have hd := (W.w_t htz z.2).hasDerivWithinAt.mul
      (((hr.dtx z (hsub hz)).mono hs).add
        ((W.logX_t htz z.2).hasDerivWithinAt.mul ((hr.dt z (hsub hz)).mono hs)))
    convert hd using 1 <;> try rfl
    simp only [weighted, Pi.add_apply, Pi.mul_apply]
    ring
  · intro z hz
    have hd := (W.w_x z.1 z.2).hasDerivWithinAt.mul
      ((hr.dxt z (hsub hz)).add
        ((W.logT_x z.1 z.2).hasDerivWithinAt.mul (hr.dx z (hsub hz))))
    convert hd using 1 <;> try rfl
    simp only [weighted, Pi.add_apply, Pi.mul_apply]
    ring
  · intro t ht
    simp only [weighted, (hr.dir t (hs ht)).1, (hr.dir t (hs ht)).2, mul_zero, and_self]

end BoundaryControl.Proof.Carleman.Weight
