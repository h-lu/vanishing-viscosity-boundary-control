module

public import Solution.SingleLevel

/-! A localized smooth trial function for the actual scalar operator. Its spectral residual is evaluated by integration by parts. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K t r s y : ℝ} {f g : ℝ → ℝ}


def residual (L : ℝ) (a c : ℝ → ℝ) (h E : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -(h^2) * deriv (deriv f) x + (Q L a c h x - E) * f x

theorem residual_cont (B : Band L a c 0) (hf : ContDiff ℝ 2 f) (h E : ℝ) :
    ContinuousOn (residual L a c h E f) (Icc 0 L) := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hc : ContinuousOn (Q L a c h) (Icc 0 L) :=
    (cont_V B.ha.continuousOn).add (continuousOn_const.mul
      (W_cont B.hL B.ha B.hc.continuousOn))
  exact (continuousOn_const.mul (hf'.continuous_deriv le_rfl).continuousOn).add
    ((hc.sub continuousOn_const).mul hf.continuous.continuousOn)

theorem residual_pair (B : Band L a c 0) (hf : ContDiff ℝ 2 f) (E : ℝ) :
    Continuous (fun h => pair L (residual L a c h E f) (residual L a c h E f)) := by
  let v := IccExtend B.hL.le (fun x => V a x)
  let w := IccExtend B.hL.le (fun x => W L a c x)
  have hv : Continuous v := continuous_IccExtend_iff.mpr (cont_V B.ha.continuousOn).domRestrict
  have hw : Continuous w := continuous_IccExtend_iff.mpr
    (W_cont B.hL B.ha B.hc.continuousOn).domRestrict
  let r := fun (h x : ℝ) => -(h^2)*deriv (deriv f) x + (v x+h*w x-E)*f x
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hd := hf'.continuous_deriv le_rfl
  have hc : Continuous (Function.uncurry r) := by
    have := hf.continuous
    unfold Function.uncurry r
    fun_prop
  have hcc : Continuous (Function.uncurry fun h x => r h x * r h x) := hc.mul hc
  refine (continuous_parametric_integral_of_continuous (μ := volume) hcc
    (isCompact_Icc (a := (0:ℝ)) (b := L))).congr ?_
  intro h
  rw [integral_Icc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with x hx
  unfold r
  rw [show v x = V a x from IccExtend_of_mem B.hL.le _ hx,
    show w x = W L a c x from IccExtend_of_mem B.hL.le _ hx]
  rfl

theorem residual_coord (H : Medium L a c h) (B : Band L a c 0)
    (hf : ContDiff ℝ 2 f) (hl : f 0 = 0) (hr : f L = 0)
    (i : Level L a c h) (E : ℝ) :
    pair L i.φ (residual L a c h E f) = (i.energy-E)*pair L i.φ f := by
  let u := fun t => h^2 * (D L i.φ t * f t - i.φ t * deriv f t)
  let g := fun t => i.φ t * residual L a c h E f t -
      (i.energy-E) * (i.φ t * f t)
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hu : ContinuousOn u (Icc 0 L) :=
    continuousOn_const.mul (((D_cont H.hL i.smooth).mul hf.continuous.continuousOn).sub
      (i.cont.mul hf'.continuous.continuousOn))
  have h₁ : ContinuousOn (fun x => i.φ x * residual L a c h E f x) (Icc 0 L) :=
    i.cont.mul (residual_cont B hf h E)
  have h₂ : ContinuousOn (fun t => (i.energy-E)*(i.φ t*f t)) (Icc 0 L) :=
    continuousOn_const.mul (i.cont.mul hf.continuous.continuousOn)
  have hg : ContinuousOn g (Icc 0 L) := h₁.sub h₂
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt u (g t) t := by
    have ht₁ := (hf.differentiable (by decide) t).hasDerivAt
    have ht₂ := (hf'.differentiable one_ne_zero t).hasDerivAt
    convert ((((DD_at i.smooth ht).mul ht₁).sub
      ((D_at i.smooth ht).mul ht₂)).const_mul (h^2)) using 1
    unfold g residual
    linear_combination f t * mode_ode i.mode ht
  apply sub_eq_zero.mp
  rw [pair,pair,← integral_const_mul,← integral_sub (integrable_dx h₁) (integrable_dx h₂)]
  exact (primitive H.hL hu hg hd).trans (by simp [u,hl,hr,i.left,i.right])

theorem residual_initial (B : Band L a c 0) (hf : ContDiff ℝ 2 f)
    (hd : 0 < δ) (he : ∀ x ∈ Icc 0 L, f x ≠ 0 → |V a x-E| < δ/2) :
    pair L (residual L a c 0 E f) (residual L a c 0 E f) ≤ (δ/2)^2 * pair L f f := by
  have hc := residual_cont B hf 0 E
  rw [pair,pair,← integral_const_mul]
  apply integral_mono_ae (integrable_dx (hc.mul hc))
    ((integrable_dx (hf.continuous.continuousOn.mul hf.continuous.continuousOn)).const_mul _)
  filter_upwards [ae_Icc L] with t ht
  simp only [Pi.mul_apply]
  simp only [residual,Q,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_mul,zero_add,add_zero,← sq,
    mul_pow]
  by_cases hz : f t = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((he t ht hz).le.trans_eq (abs_of_pos (half_pos hd)).symm))
    (sq_nonneg _)

end BoundaryControl.Proof.Spectrum
