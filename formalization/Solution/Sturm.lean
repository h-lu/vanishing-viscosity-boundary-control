module

public import Solution.Approximation

/-! The real Sturm–Liouville problem. Green's formula is proved with both boundary terms and the original normalization. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

def W (L : ℝ) (a c : ℝ → ℝ) (x : ℝ) := c x - derivWithin a (Icc 0 L) x / 2
def Q (L : ℝ) (a c : ℝ → ℝ) (h x : ℝ) := V a x + h * W L a c x

structure Medium (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) : Prop where
  hL : 0 < L
  ha : ContDiffOn ℝ ∞ a (Icc 0 L)
  hc : ContDiffOn ℝ ∞ c (Icc 0 L)
  hh : 0 < h

def D (L : ℝ) (u : ℝ → ℝ) := derivWithin u (Icc 0 L)

abbrev Smooth (L : ℝ) (u : ℝ → ℝ) := ContDiffOn ℝ 2 u (Icc 0 L)

def pair (L : ℝ) (u v : ℝ → ℝ) := ∫ x, u x * v x ∂dx L
def form (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) (u v : ℝ → ℝ) :=
  ∫ x, h^2 * (D L u x * D L v x) + Q L a c h x * (u x * v x) ∂dx L

theorem W_cont (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContinuousOn c (Icc 0 L)) : ContinuousOn (W L a c) (Icc 0 L) :=
  hc.sub ((ha.continuousOn_derivWithin (uniqueDiffOn_Icc hL) (by simp)).div_const 2)

theorem Medium.cont (H : Medium L a c h) : ContinuousOn (Q L a c h) (Icc 0 L) :=
  (cont_V H.ha.continuousOn).add (continuousOn_const.mul
    (W_cont H.hL H.ha H.hc.continuousOn))

theorem D_eq (u : ℝ → ℝ) (hx : x ∈ Ioo 0 L) : D L u x = deriv u x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

theorem D_cont (hL : 0 < L) (hu : Smooth L u) : ContinuousOn (D L u) (Icc 0 L) :=
  hu.continuousOn_derivWithin (uniqueDiffOn_Icc hL) (by decide)

theorem D_at (hu : Smooth L u) (hx : x ∈ Ioo 0 L) :
    HasDerivAt u (D L u x) x :=
  (hu.differentiableOn (by decide) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem DD_at (hu : Smooth L u) (hx : x ∈ Ioo 0 L) :
    HasDerivAt (D L u) (deriv (deriv u) x) x := by
  have hd := ((hu.contDiffAt (Icc_mem_nhds hx.1 hx.2)).derivWithin
    (m := 1) le_rfl).differentiableAt one_ne_zero
  exact hd.hasDerivAt.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using D_eq u hy)

theorem mode_ode (hu : Mode L a c h E u) (hx : x ∈ Ioo 0 L) :
    -(h^2) * deriv (deriv u) x + Q L a c h x * u x = E * u x := by
  simpa only [Q,W,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] using hu.2.2.2 x hx

theorem form_cont (H : Medium L a c h) (hu : Smooth L u) (hv : Smooth L v) :
    ContinuousOn (fun x => h^2 * (D L u x * D L v x) +
      Q L a c h x * (u x * v x)) (Icc 0 L) :=
  (continuousOn_const.mul ((D_cont H.hL hu).mul (D_cont H.hL hv))).add
    (H.cont.mul (hu.continuousOn.mul hv.continuousOn))

theorem pair_symm (L : ℝ) (u v : ℝ → ℝ) : pair L u v = pair L v u :=
  integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem form_symm (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) (u v : ℝ → ℝ) :
    form L a c h u v = form L a c h v u :=
  integral_congr_ae (Eventually.of_forall fun _ => by ring)

theorem primitive (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (hv : ContinuousOn v (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt u (v x) x) :
    (∫ x, v x ∂dx L) = u L - u 0 := by
  rw [integral_dx hL.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hu hd
    (hv.intervalIntegrable_of_Icc hL.le)

theorem green_formula (H : Medium L a c h) (hu : Mode L a c h E u) (hv : Smooth L v) :
    form L a c h u v - E * pair L u v = h^2 * (D L u L * v L - D L u 0 * v 0) := by
  let f := fun x => h^2 * (D L u x * v x)
  let g := fun x => h^2 * (D L u x * D L v x) + Q L a c h x * (u x * v x) -
    E * (u x * v x)
  have hf : ContinuousOn f (Icc 0 L) :=
    continuousOn_const.mul ((D_cont H.hL hu.1).mul hv.continuousOn)
  have he : ContinuousOn (fun x => E * (u x * v x)) (Icc 0 L) := (continuousOn_const (c := E)).mul (hu.1.continuousOn.mul hv.continuousOn)
  have hg : ContinuousOn g (Icc 0 L) := (form_cont H hu.1 hv).sub he
  have hd (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt f (g x) x := by
    have hj := ((DD_at hu.1 hx).mul (D_at hv hx)).const_mul (h^2)
    convert hj using 1
    unfold g
    linear_combination v x * mode_ode hu hx
  rw [form, pair,← integral_const_mul,← integral_sub
    (integrable_dx (form_cont H hu.1 hv)) (integrable_dx he)]
  exact (primitive H.hL hf hg hd).trans (mul_sub _ _ _).symm

theorem form_mode (H : Medium L a c h) (hu : Mode L a c h E u) (hv : Smooth L v)
    (hl : v 0 = 0) (hr : v L = 0) : form L a c h u v = E * pair L u v := by
  have hq := green_formula H hu hv
  rw [hl,hr,mul_zero,mul_zero,sub_zero,mul_zero] at hq
  exact sub_eq_zero.mp hq

theorem orthogonal (H : Medium L a c h) (hu : Mode L a c h E u) (hv : Mode L a c h J v)
    (hne : E ≠ J) : pair L u v = 0 := by
  have he := form_mode H hu hv.1 hv.2.1 hv.2.2.1
  rw [form_symm,form_mode H hv hu.1 hu.2.1 hu.2.2.1,pair_symm] at he
  exact (mul_eq_zero.mp (show (E-J) * pair L u v = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

end BoundaryControl.Proof.Spectrum
