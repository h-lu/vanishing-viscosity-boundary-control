module

public import Solution.Bend

/-! A common primitive along the two sides of each finite hyperbolic contour, for functions holomorphic only to the right of 1. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}

namespace Bend


def domain : Set ℂ := {z | 1 < z.re}

theorem domain_open : IsOpen domain := isOpen_lt continuous_const continuous_re

theorem inside (hd : 1 < d) (t : ℝ) : path d t ∈ domain := by
  change 1 < (path d t).re
  rw [path_re]
  exact hd.trans_le (shift_le_radius _ _)

theorem on_wall (hd : 1 < d) (R t : ℝ) : wallPath d R t ∈ domain := by
  change 1 < (wallPath d R t).re
  rw [wall_re]
  exact hd.trans_le (shift_le_radius _ _)

theorem common (hd : 1 < d) (hf : DifferentiableOn ℂ f domain) (s : ℝ) :
    ∃ g : ℂ → ℂ, ∀ z : ℂ, d ≤ z.re → z.re ≤ s → |z.im| ≤ s → HasDerivAt g (f z) z := by
  obtain ⟨M,hM⟩ := exists_gt (max (max 1 s) ((d^2+s^2)/(2*(d-1))))
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀ (by linarith)] at hM
  have h₀ := sub_pos.mpr hM.1.1
  have hsub : Metric.ball (M:ℂ) (M-1) ⊆ domain := by
    intro z hz
    rw [Metric.mem_ball,dist_eq_norm] at hz
    have hv := (abs_re_le_norm _).trans_lt hz
    rw [sub_re,ofReal_re,abs_lt] at hv
    change 1 < z.re
    linarith
  obtain ⟨g,hg⟩ := (hf.mono hsub).isExactOn_ball
  refine ⟨g,fun z hz hu hv => hg z ?_⟩
  rw [Metric.mem_ball,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 h₀.le
  rw [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,← sq,← sq]
  have h₁ : (z.re-M)^2 ≤ (M-d)^2 := by
    rw [← neg_sq (z.re-M),neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hu.trans hM.1.2.le)) (by linarith) 2
  have h₂ : z.im^2 ≤ s^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  linarith [hM.2]

theorem common_dslope (hd : 1 < d) (hf : DifferentiableOn ℂ f domain) (E R : ℝ) (hr : 0 ≤ R) :
    ∃ g : ℂ → ℂ, (∀ t ∈ uIcc (-R) R, HasDerivAt g (dslope f (↑E) (path d t)) (path d t)) ∧
      (∀ t ∈ uIcc (-R) R, HasDerivAt g (dslope f (↑E) (wallPath d R t)) (wallPath d R t)) := by
  have hs : DifferentiableOn ℂ (dslope f (↑E)) domain :=
    fun w hw => ((hf.analyticAt (domain_open.mem_nhds hw)).dslope _).differentiableAt.differentiableWithinAt
  obtain ⟨g,hg⟩ := common hd hs (radius d R)
  have hv (t) (ht : t ∈ uIcc (-R) R) : |t| ≤ R := by
    rw [uIcc_of_le (by linarith : -R ≤ R)] at ht
    exact abs_le.mpr ht
  refine ⟨g,fun t ht => hg _ ?_ ?_ ?_,fun t ht => hg _ ?_ ?_ ?_⟩
  · rw [path_re]; exact shift_le_radius _ _
  · rw [path_re]
    apply Real.sqrt_le_sqrt
    exact add_le_add (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv t ht) 2) le_rfl
  · rw [path_im]; exact (hv t ht).trans (le_radius _ _)
  · rw [wall_re]; exact shift_le_radius _ _
  · rw [wall_re]
  · rw [wall_im]; exact (hv t ht).trans (le_radius _ _)

end Bend

end BoundaryControl.Proof.Short
