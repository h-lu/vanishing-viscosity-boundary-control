module

public import Solution.Wronskian
public import Mathlib.Analysis.Complex.Schwarz

/-! A normalized zero-free factor on a large disk is nearly constant under subexponential boundary growth. Only the Schwarz lemma and the maximum modulus principle are needed. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Determinant

open Complex Metric

variable {z w : ℂ} {R A : ℝ} {f g : ℂ → ℂ}

theorem log_on_disk (hR : 0 < R) (hf : Differentiable ℂ f)
    (hn : ∀ w ∈ ball (0:ℂ) R, f w ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ DifferentiableOn ℂ F (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R, f z = f 0 * Complex.exp (F z) := by
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 R) :=
    hf.deriv.differentiableOn.div hf.differentiableOn hn
  obtain ⟨F,h₀,hF⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨F,h₀,fun z hz => (hF _ hz).differentiableAt.differentiableWithinAt,?_⟩
  let u := fun z => f z * Complex.exp (-F z)
  have he (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt u (0:ℂ) z := by
    convert (hf z).hasDerivAt.mul (hF _ hz).neg.cexp using 1
    have := hn _ hz
    simp only [Pi.neg_apply]
    field_simp
    ring
  intro z hz
  have e : u z = u 0 := by
    refine (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (he w hw).differentiableAt.differentiableWithinAt) ?_ hz (mem_ball_self hR)
    intro w hw
    rw [fderivWithin_of_isOpen isOpen_ball hw,(he w hw).hasFDerivAt.fderiv]
    ext
    simp
  simpa [u,h₀,Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] using e

private theorem fraction_lt (hA : 0 < A) (hz : z.re < A) :
    ‖z‖ < ‖(2*A:ℂ)-z‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  norm_num
  nlinarith

theorem log_estimate (hA : 0 < A) (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (h₀ : g 0 = 0) (hb : ∀ w ∈ ball (0:ℂ) R, (g w).re < A) (hz : 2*‖z‖ < R) :
    ‖g z‖ ≤ 4*A*‖z‖/R := by
  let G := fun w => g w / ((2*A:ℂ)-g w)
  have hl (w : ℂ) (hw : w ∈ ball (0:ℂ) R) := fraction_lt hA (hb w hw)
  have hp (w : ℂ) (hw : w ∈ ball (0:ℂ) R) := (norm_nonneg _).trans_lt (hl w hw)
  have hd : DifferentiableOn ℂ G (ball 0 R) :=
    hg.div ((differentiableOn_const _).sub hg) fun w hw => norm_pos_iff.mp (hp w hw)
  have hG : G 0 = 0 := by simp [G,h₀]
  have hm : MapsTo G (ball 0 R) (closedBall (G 0) 1) := by
    intro w hw
    rw [mem_closedBall,hG,dist_zero_right]
    unfold G
    rw [norm_div,div_le_iff₀ (hp _ hw),one_mul]
    exact (hl _ hw).le
  have hz' : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith [norm_nonneg z])
  have hu := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz'
  rw [hG,dist_zero_right,dist_zero_right] at hu
  unfold G at hu
  rw [norm_div,div_le_iff₀ (hp _ hz')] at hu
  have hr : ‖(2*A:ℂ)-g z‖ ≤ 2*A+‖g z‖ := by
    simpa [norm_mul,abs_of_pos hA] using (norm_sub_le (2*A:ℂ) (g z))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hR] at hu
  rw [le_div_iff₀ hR]
  nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg z),
    mul_le_mul_of_nonneg_left hz.le (norm_nonneg (g z))]


theorem disk_convergence {G : ℝ → ℂ → ℂ} (hw : w ≠ 0)
    (he : ∀ R > 0, Differentiable ℂ (G R))
    (hn : ∀ R > 0, ∀ z ∈ ball (0:ℂ) R, G R z ≠ 0)
    (h₀ : ∀ R > 0, G R 0 = w)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ R > 0, ∀ z : ℂ, ‖z‖ = R →
      ‖G R z‖ ≤ Real.exp (C + ε*R)) (z : ℂ) :
    Tendsto (fun R => G R z) atTop (𝓝 w) := by
  rw [tendsto_def]
  intro U hU
  have hu : ∀ᶠ x : ℂ in 𝓝 0, w * Complex.exp x ∈ U := by
    have hx : Continuous (fun x => w * Complex.exp x) := by fun_prop
    exact hx.continuousAt (x := 0) (by simpa using hU)
  obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.mp hu
  let ε := δ/(8*(‖z‖+1))
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC⟩ := hb ε hp
  filter_upwards [eventually_gt_atTop (2*‖z‖),
    eventually_gt_atTop ((C-Real.log ‖w‖)/ε)] with R hz hR'
  have hR : 0 < R := by linarith [norm_nonneg z]
  obtain ⟨F,hF₀,hF,hg⟩ := log_on_disk hR (he R hR) (hn R hR)
  have hF' (v : ℂ) (hv : v ∈ ball (0:ℂ) R) : (F v).re < 2*ε*R := by
    have hm : ‖G R v‖ ≤ Real.exp (C+ε*R) := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (he R hR).diffContOnCl _ (subset_closure hv)
      intro x hx
      rw [frontier_ball _ hR.ne',mem_sphere,dist_zero_right] at hx
      exact hC R hR x hx
    rw [hg _ hv,h₀ R hR,norm_mul,Complex.norm_exp,← Real.exp_log (norm_pos_iff.mpr hw),
      ← Real.exp_add,Real.exp_le_exp] at hm
    linarith [(div_lt_iff₀ hp).mp hR']
  have hu := log_estimate (by positivity) hR hF hF₀ hF' hz
  change G R z ∈ U
  rw [hg _ (mem_ball_zero_iff.mpr (by linarith [norm_nonneg z])),h₀ R hR]
  apply hsub
  rw [dist_zero_right]
  apply hu.trans_lt
  rw [show 4*(2*ε*R)*‖z‖/R = δ*‖z‖/(‖z‖+1) by unfold ε; field_simp; ring]
  rw [div_lt_iff₀ (by positivity)]
  linarith

end BoundaryControl.Proof.Spectrum.Determinant
