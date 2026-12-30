module

public import Solution.Density

/-! Approximation at the controlled endpoint, with error bounded by ε times the distance to it. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Dirichlet

variable {L h : ℝ} {a c u : ℝ → ℝ}

theorem const_slope {v : ℝ → ℝ} {k : ℝ}
    (hd : ∀ x ∈ Icc 0 L, HasDerivWithinAt v k (Icc 0 L) x)
    {x : ℝ} (hx : x ∈ Icc 0 L) : v x - v 0 = x * k := by
  have hc : ContinuousOn v (Icc 0 L) := fun x h => (hd x h).continuousWithinAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hc.mono (Icc_subset_Icc_right hx.2)) (f' := fun _ => k)
    (fun y hy => (hd y ⟨hy.1.le,hy.2.le.trans hx.2⟩).hasDerivAt
      (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))) intervalIntegrable_const]
  simp

theorem sol_surj (hL : 0 < L) (hu : ContDiffOn ℝ 2 u (Icc 0 L)) (hl : u 0 = 0)
    (hr : u L = 0) : ∃ g : Data L, EqOn (solution g) u (Icc 0 L) := by
  let s := Icc (0 : ℝ) L
  let v := derivWithin u s
  have hv : ContDiffOn ℝ 1 v s := hu.derivWithin (uniqueDiffOn_Icc hL) le_rfl
  let w := derivWithin v s
  have hw : ContinuousOn w s := hv.continuousOn_derivWithin (uniqueDiffOn_Icc hL) le_rfl
  let g := (memLp_dx hw.neg).toLp _
  have e : g =ᵐ[dx L] -w := (memLp_dx hw.neg).coeFn_toLp
  have hs (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt (slope g - v) 0 s x := by
    have H := (slope_deriv hL hw.neg e hx).sub
      ((hv.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
    simpa only [Pi.neg_apply,neg_neg,sub_self,w] using H
  let k := (slope g - v) 0
  have hd (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt (solution g - u) k s x := by
    have hk : slope g x - v x = k := sub_eq_zero.mp
      ((const_slope hs hx).trans (mul_zero _))
    rw [← hk]
    exact (solution_deriv hL g hx).sub
      ((hu.differentiableOn (by decide) x hx).hasDerivWithinAt)
  have he (x : ℝ) (hx : x ∈ s) : solution g x - u x = x * k := by
    simpa only [Pi.sub_apply,solution_zero,hl,sub_zero] using const_slope hd hx
  have hk : k = 0 := by
    have H := he L (right_mem_Icc.mpr hL.le)
    rw [solution_right hL,hr,sub_self] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hL.ne'
  exact ⟨g,fun x hx => sub_eq_zero.mp ((he x hx).trans (by rw [hk,mul_zero]))⟩

theorem approximate (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hh : 0 < h)
    (hu : ContDiffOn ℝ 2 u (Icc 0 L)) (hl : u 0 = 0) (hr : u L = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Modes L a c h, ∀ x ∈ Icc 0 L, |z.state 0 x - u x| ≤ x * ε := by
  obtain ⟨W, σ, hs⟩ := exists_shift hL ha hc hh
  have hv := hu.div ((gauge_smooth hL ha h).of_le (by simp)) (fun _ _ => Real.exp_ne_zero _)
  obtain ⟨g,hg⟩ := sol_surj hL hv (by simp [hl]) (by simp [hr])
  obtain ⟨z,hz⟩ := approx_range hs ha (g + mult W.cont (green W.hL g)) hε
  refine ⟨z,fun x hx => ?_⟩
  specialize hz x hx
  rwa [W.pre_add,hg hx,Pi.div_apply,mul_div_cancel₀ _ (show gauge a h x ≠ 0 from
    Real.exp_ne_zero _)] at hz

end BoundaryControl.Proof.Dirichlet
