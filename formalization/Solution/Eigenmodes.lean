module

public import Solution.Resolvent
public import Solution.ModePairs

/-! Closed interval regularity and exact identification of the Dirichlet resolvent eigenmodes. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Dirichlet

variable {L h : ℝ} {a c u : ℝ → ℝ} {f : Data L}

theorem solution_C2 (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (he : f =ᵐ[dx L] u) : ContDiffOn ℝ 2 (solution f) (Icc 0 L) := by
  have hs : ContDiffOn ℝ 1 (slope f) (Icc 0 L) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)]
    exact ⟨fun _ hx => (slope_deriv hL hu he hx).differentiableWithinAt,
      hu.neg.congr fun _ hx => (slope_deriv hL hu he hx).derivWithin
        (uniqueDiffOn_Icc hL _ hx)⟩
  apply (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Icc hL)).mpr
  exact ⟨fun _ hx => (solution_deriv hL f hx).differentiableWithinAt, by simp,
    hs.congr fun _ hx =>
      (solution_deriv hL f hx).derivWithin (uniqueDiffOn_Icc hL _ hx)⟩

theorem solution_second (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (he : f =ᵐ[dx L] u) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    deriv (deriv (solution f)) x = -u x := by
  have eq : deriv (solution f) =ᶠ[𝓝 x] slope f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ((solution_deriv hL f (Ioo_subset_Icc_self hy)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).deriv
  exact eq.deriv_eq.trans ((slope_deriv hL hu he (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv

/-- The shift is chosen only to make the multiplication operator positive. -/
def Shift (W : Potential L) (a c : ℝ → ℝ) (h σ : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 L, h^2 * W.w x = V a x + h * (c x - deriv a x / 2) + σ

theorem exists_shift (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hh : 0 < h) :
    ∃ (W : Potential L) (σ : ℝ), Shift W a c h σ := by
  let U := fun x => V a x + h * (c x - derivWithin a (Icc 0 L) x / 2)
  have hU : ContinuousOn U (Icc 0 L) :=
    (cont_V ha.continuousOn).add (continuousOn_const.mul
      (hc.continuousOn.sub ((ha.continuousOn_derivWithin
        (uniqueDiffOn_Icc hL) (by simp)).div_const 2)))
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  let σ := N + h^2
  let W : Potential L := ⟨hL,fun x => (U x + σ) / h^2,
    (hU.add continuousOn_const).div_const _,by
      intro x hx
      have hn := hN x hx
      rw [Real.norm_eq_abs] at hn
      apply (le_div_iff₀ (by positivity : 0 < h^2)).mpr
      dsimp [σ]
      linarith [(abs_le.mp hn).1]⟩
  refine ⟨W, σ, fun x hx => ?_⟩
  change h^2 * ((U x + σ) / h^2) = _
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne'),show U x =
    V a x + h * (c x - deriv a x / 2) by
      simp only [U,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]]

namespace Potential

variable {W : Potential L} {σ μ : ℝ}

theorem pre_eigen_ae (hμ : μ ≠ 0) (he : W.R f = μ • f) :
    W.pre f =ᵐ[dx L] fun x => μ⁻¹ * solution (W.pre f) x -
      W.w x * solution (W.pre f) x := by
  have hr : W.R f =ᵐ[dx L] solution (W.pre f) := green_ae W.hL _
  have hf : f = μ⁻¹ • W.R f := by rw [he,inv_smul_smul₀ hμ]
  have hd := eq_sub_of_add_eq (W.split f)
  filter_upwards [hr, mult_ae W.cont (W.R f), Lp.coeFn_smul μ⁻¹ (W.R f),
    Lp.coeFn_sub f (mult W.cont (W.R f))] with x h₁ h₂ h₃ h₄
  rw [← hf] at h₃
  rw [← hd] at h₄
  rw [h₄,Pi.sub_apply,h₂,h₃,Pi.smul_apply,smul_eq_mul,h₁]

theorem eigen_mode (hs : Shift W a c h σ) (hμ : μ ≠ 0) (he : W.R f = μ • f) :
    Mode L a c h (h^2 * μ⁻¹ - σ) (solution (W.pre f)) := by
  have eq := pre_eigen_ae hμ he
  have hg := solution_cont W.hL (W.pre f)
  have hc := (continuousOn_const (c := μ⁻¹) |>.mul hg).sub (W.cont.mul hg)
  refine ⟨solution_C2 W.hL hc eq, solution_zero _, solution_right W.hL _, fun x hx => ?_⟩
  rw [solution_second W.hL hc eq hx,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply]
  linear_combination -solution (W.pre f) x * hs x hx

end Potential
end BoundaryControl.Proof.Dirichlet
