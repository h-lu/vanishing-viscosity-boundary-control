module

public import Solution.ForwardRate

/-! Finite spectral products and the primitive of the sum of the two traces. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


def logRatio (E d : ℝ) := Real.log (E+d) - Real.log (E-d)
def logProduct (S : Finset (Level L a c h)) (d : ℝ) :=
  h * ∑ i ∈ S, logRatio i.energy d
def finiteSpeed (S : Finset (Level L a c h)) (d : ℝ) := weight S d + weight S (-d)

theorem logRatio_nonneg (hd : 0 ≤ d) (he : d < E) : 0 ≤ logRatio E d :=
  sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr he) (by linarith))

theorem logRatio_mono (ht : 0 ≤ t) (hs : t ≤ s) (he : s < E) :
    logRatio E t ≤ logRatio E s := by
  have hp := ht.trans_lt (hs.trans_lt he)
  exact sub_le_sub (Real.log_le_log (by positivity) (by linarith))
    (Real.log_le_log (sub_pos.mpr he) (by linarith))

theorem logProduct_nonneg (hh : 0 < h) (hd : 0 ≤ d) (he : ∀ i ∈ S, d < i.energy) :
    0 ≤ logProduct S d :=
  mul_nonneg hh.le (Finset.sum_nonneg fun i hi => logRatio_nonneg hd (he i hi))

theorem logProduct_mono (hh : 0 < h) (ht : 0 ≤ t) (hs : t ≤ s)
    (he : ∀ i ∈ S, s < i.energy) : logProduct S t ≤ logProduct S s :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => logRatio_mono ht hs (he i hi)) hh.le

theorem logProduct_zero (S : Finset (Level L a c h)) : logProduct S 0 = 0 := by
  simp [logProduct,logRatio]

theorem logProduct_deriv (hd : 0 ≤ d) (he : ∀ i ∈ S, d < i.energy) :
    HasDerivAt (logProduct S) (finiteSpeed S d) d := by
  have hf (i : Level L a c h) (hi : i ∈ S) :
      HasDerivAt (logRatio i.energy) (1/(i.energy+d)+1/(i.energy+-d)) d := by
    have hp := hd.trans_lt (he _ hi)
    simpa only [logRatio,sub_eq_add_neg,neg_div,neg_neg] using!
      (((hasDerivAt_id' d).const_add i.energy).log (by positivity)).fun_sub
        (((hasDerivAt_id' d).const_sub i.energy).log (sub_pos.mpr (he _ hi)).ne')
  have hu := (HasDerivAt.fun_sum (A := fun i : Level L a c h => logRatio i.energy) hf).const_mul h
  unfold logProduct
  simpa only [finiteSpeed,weight,Finset.mul_sum,mul_add,← mul_div_assoc,
    mul_one,Finset.sum_add_distrib] using! hu

theorem logProduct_cont (he : ∀ i ∈ S, D < i.energy) :
    ContinuousOn (logProduct S) (Icc 0 D) :=
  fun _ ht => (logProduct_deriv ht.1 (fun _ hi => ht.2.trans_lt (he _ hi))).continuousAt.continuousWithinAt

theorem finiteSpeed_cont (he : ∀ i ∈ S, D < i.energy) :
    ContinuousOn (finiteSpeed S) (Icc 0 D) := by
  have hc (i : Level L a c h) (hi : i ∈ S) :
      ContinuousOn (fun t => h/(i.energy+t)) (Icc 0 D) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => (show 0 < i.energy+x by linarith [he i hi,hx.1,hx.2]).ne')
  have hc' (i : Level L a c h) (hi : i ∈ S) :
      ContinuousOn (fun t => h/(i.energy+-t)) (Icc 0 D) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id.neg)
      (fun x hx => (show 0 < i.energy+-x by linarith [he i hi,hx.2]).ne')
  exact (continuousOn_finsetSum S hc).add (continuousOn_finsetSum S hc')

theorem finiteSpeed_integral (ht : 0 ≤ t) (hs : t ≤ s) (he : ∀ i ∈ S, s < i.energy) :
    (∫ w in t..s, finiteSpeed S w) = logProduct S s - logProduct S t := by
  have hm : Icc t s ⊆ Icc 0 s := Icc_subset_Icc_left ht
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs ((logProduct_cont he).mono hm)
    (fun _ hw => logProduct_deriv (ht.trans hw.1.le) (fun _ hi => hw.2.trans (he _ hi)))
    (((finiteSpeed_cont he).mono hm).intervalIntegrable_of_Icc hs)

theorem phase_upper (B : Band L a c (-D)) (hh : 0 < h)
    (hb : ∀ t ∈ Icc 0 L, Band.gap L a (-D) ≤ Q L a c h t + -D)
    (hd : 0 < d) (hD : d ≤ D) (S : Finset (Level L a c h)) :
    logProduct S d ≤ (1+h*B.C) * phase L a d := by
  have h₁ : D < m L a := by linarith [B.low]
  have he (i : Level L a c h) (_ : i ∈ S) : d < i.energy := by
    linarith [B.gap_energy hh hb (le_refl (-D)) i]
  have hc := speed_cont B.hL B.ha.continuousOn (hD.trans_lt h₁)
  rw [← sub_zero (logProduct S d),← logProduct_zero S,← finiteSpeed_integral le_rfl hd.le he,
    phase,Dirichlet.prim,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hd.le
    ((finiteSpeed_cont he).intervalIntegrable_of_Icc hd.le)
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc hd.le)
  intro t ht
  simp only [Pi.mul_apply,speed,mul_add]
  exact add_le_add (B.weight_upper hh hb S (by linarith [ht.1,ht.2]))
    (B.weight_upper hh hb S (by linarith [ht.2]))

end BoundaryControl.Proof.Spectrum.Forward
