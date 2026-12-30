module

public import Solution.BarrierGrowth

/-! Normalization on arbitrary subintervals and the stress identity near the right endpoint. -/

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


theorem sub_norm (i : Level L a c h) (hx : 0 ≤ x) (hy : y ≤ L) (hxy : x ≤ y) :
    (∫ t in x..y, i.φ t^2) ≤ 1 := by
  refine (intervalIntegral.integral_mono_interval hx hxy hy
    (Eventually.of_forall fun z => sq_nonneg (i.φ z))
      ((i.cont.pow 2).intervalIntegrable_of_Icc (μ := volume) (hx.trans (hxy.trans hy)))).trans_eq ?_
  rw [← integral_dx (hx.trans (hxy.trans hy))]
  simpa only [pair,sq] using! i.norm

theorem sub_bound (i : Level L a c h) (hx : 0 ≤ x) (hy : y ≤ L) (hxy : x ≤ y)
    (hm : ∀ t ∈ Icc x y, K ≤ i.φ t^2) : (y-x)*K ≤ 1 := by
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  exact (intervalIntegral.integral_mono_on hxy intervalIntegrable_const
    (((i.cont.pow 2).mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy) hm).trans
    (sub_norm i hx hy hxy)

theorem stress_local (B : Band L a c 0) (hh : 0 < h) (i : Level L a c h)
    (hy : y ∈ Icc 0 L) (hm : 0 ≤ M) (hd : ∀ t ∈ Icc y L, |D L (Q L a c h) t| ≤ M) :
    i.stress y ≤ i.rightFlux^2+M := by
  let W := i.flow (B.medium hh)
  let g t := -D L (Q L a c h) t * i.φ t^2
  have hc : ContinuousOn i.stress (Icc y L) :=
    ((W.vc.pow 2).add ((continuousOn_const.sub (B.medium hh).cont).mul
      (i.cont.pow 2))).mono (Icc_subset_Icc_left hy.1)
  have hg : ContinuousOn g (Icc y L) :=
    ((d_smooth B.hL (q_smooth B h)).continuousOn.neg.mul
      (i.cont.pow 2)).mono (Icc_subset_Icc_left hy.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2 hc
    (fun t ht => i.stress_deriv (B.medium hh) (Ioo_subset_Ioo_left hy.1 ht))
    (hg.intervalIntegrable_of_Icc (μ := volume) hy.2)
  have ht : i.stress L = i.rightFlux^2 := by simp [Level.stress,Level.rightFlux,i.right]
  have hi : IntervalIntegrable (fun t => -M*i.φ t^2) volume y L :=
    ((continuousOn_const.mul (i.cont.pow 2)).mono
      (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2
  have hl := intervalIntegral.integral_mono_on hy.2 hi (hg.intervalIntegrable_of_Icc hy.2)
    (fun t ht => mul_le_mul_of_nonneg_right
      (neg_le_neg ((le_abs_self _).trans (hd t ht))) (sq_nonneg (i.φ t)))
  rw [intervalIntegral.integral_const_mul,he,ht] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (sub_norm i hy.1 le_rfl hy.2) hm]

end BoundaryControl.Proof.Endpoint.Edge
