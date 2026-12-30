module

public import Solution.Sturm

/-! Uniqueness at the left endpoint, simplicity and normalized spectral levels. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

theorem zero_of_left (H : Medium L a c h) (hu : Mode L a c h E u) (hz : D L u 0 = 0) :
    EqOn u 0 (Icc 0 L) := by
  let w := fun x => (Q L a c h x - E) / h^2
  have hw : ContinuousOn w (Icc 0 L) := (H.cont.sub continuousOn_const).div_const _
  have hode (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt (D L u) (w x * u x) x := by
    convert DD_at hu.1 hx using 1
    unfold w
    rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 H.hh.ne')]
    linear_combination mode_ode hu hx
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => 1+w y) (Icc 0 L) from continuousOn_const.add hw)
  let f := fun y => Real.exp (-K*y) * (u y^2 + D L u y^2)
  have hc : ContinuousOn f (Icc 0 L) := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn.mul
      ((hu.1.continuousOn.pow 2).add ((D_cont H.hL hu.1).pow 2))
  have hd (y : ℝ) (hy : y ∈ Ioo 0 L) :
      HasDerivAt f (Real.exp (-K*y) *
        (2*(1+w y)*(u y*D L u y) - K*(u y^2 + D L u y^2))) y := by
    have he := ((hasDerivAt_id' y).const_mul (-K)).exp.mul
      (((D_at hu.1 hy).pow 2).add ((hode y hy).pow 2))
    convert he using 1
    simp only [Pi.add_apply,Pi.pow_apply]
    ring
  have hm : AntitoneOn f (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun _ hy => (hd _ hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hd _ hy).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hn := hK y (Ioo_subset_Icc_self hy)
      rw [Real.norm_eq_abs] at hn
      have he := mul_le_mul_of_nonneg_right hn (sq_nonneg (u y) |>.trans
        (le_add_of_nonneg_right (sq_nonneg (D L u y))))
      rcases le_total 0 (1 + w y) with hp|hp
      · rw [abs_of_nonneg hp] at he
        linarith [mul_nonneg hp (sq_nonneg (u y-D L u y))]
      · rw [abs_of_nonpos hp] at he
        linarith [mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg (u y+D L u y))]
  intro y hy
  have he : f y ≤ 0 := (hm (left_mem_Icc.mpr H.hL.le) hy hy.1).trans_eq
    (by simp [f,hu.2.1,hz])
  have hf : u y^2 + D L u y^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right he (Real.exp_pos _)
  change u y = 0
  nlinarith [sq_nonneg (D L u y)]

theorem mode_sub (hu : Mode L a c h E u) (hv : Mode L a c h E v) :
    Mode L a c h E (u-v) := by
  refine ⟨hu.1.sub hv.1, by simp [hu.2.1,hv.2.1], by simp [hu.2.2.1,hv.2.2.1],fun x hx => ?_⟩
  have hd : deriv (u-v) =ᶠ[𝓝 x] (deriv u - deriv v) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact deriv_sub (D_at hu.1 hy).differentiableAt (D_at hv.1 hy).differentiableAt
  have hd' {f : ℝ → ℝ} (hf : Smooth L f) :=
    ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).derivWithin (m := 1) le_rfl).differentiableAt
      one_ne_zero
  rw [hd.deriv_eq,deriv_sub (hd' hu.1) (hd' hv.1),Pi.sub_apply]
  linear_combination hu.2.2.2 x hx - hv.2.2.2 x hx

def Level (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) :=
  {E : ℝ // ∃ u, Mode L a c h E u ∧ pair L u u = 1}

namespace Level

variable (i j : Level L a c h)

def energy : ℝ := i.val
def φ : ℝ → ℝ := i.property.choose
def rate : ℝ := i.energy / h
def flux : ℝ := h * D L i.φ 0

theorem mode : Mode L a c h i.energy i.φ := i.property.choose_spec.1
theorem norm : pair L i.φ i.φ = 1 := i.property.choose_spec.2
theorem smooth : Smooth L i.φ := i.mode.1
theorem left : i.φ 0 = 0 := i.mode.2.1
theorem right : i.φ L = 0 := i.mode.2.2.1
theorem cont : ContinuousOn i.φ (Icc 0 L) := i.smooth.continuousOn

theorem energy_inj (he : i.energy = j.energy) : i = j := Subtype.ext he

theorem off (H : Medium L a c h) (hne : i ≠ j) : pair L i.φ j.φ = 0 :=
  orthogonal H i.mode j.mode (fun h => hne (i.energy_inj j h))

theorem trace_ne (H : Medium L a c h) : D L i.φ 0 ≠ 0 := by
  intro hz
  have he : pair L i.φ i.φ = 0 := by
    have hv := zero_of_left H i.mode hz
    apply integral_eq_zero_of_ae
    filter_upwards [ae_Icc L] with x hx
    simp only [hv hx,Pi.zero_apply,zero_mul]
  exact one_ne_zero (i.norm.symm.trans he)

theorem flux_ne (H : Medium L a c h) : i.flux ≠ 0 :=
  mul_ne_zero H.hh.ne' (i.trace_ne H)

theorem simple (H : Medium L a c h) (hu : Mode L a c h i.energy u) :
    ∃ s : ℝ, EqOn u (fun x => s * i.φ x) (Icc 0 L) := by
  let s := D L u 0 / D L i.φ 0
  have hv := mode_scale i.mode s
  have hl : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr H.hL.le
  have he : D L (u - fun x => s * i.φ x) 0 = 0 := by
    rw [D,derivWithin_sub (hu.1.differentiableOn (by decide) 0 hl)
      (hv.1.differentiableOn (by decide) 0 hl),derivWithin_const_mul_field]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (i.trace_ne H)).symm
  exact ⟨s,fun x hx => sub_eq_zero.mp (zero_of_left H (mode_sub hu hv) he hx)⟩

theorem energy_lower (H : Medium L a c h) {μ : ℝ}
    (hl : ∀ x ∈ Icc 0 L, μ ≤ Q L a c h x) : μ ≤ i.energy := by
  have he := form_mode H i.mode i.smooth i.left i.right
  rw [i.norm,mul_one] at he
  rw [← he,show μ = μ * pair L i.φ i.φ by rw [i.norm,mul_one]]
  unfold pair form
  rw [← integral_const_mul]
  apply integral_mono_ae (((integrable_dx (i.cont.mul i.cont))).const_mul _)
    (integrable_dx (form_cont H i.smooth i.smooth))
  filter_upwards [ae_Icc L] with x hx
  exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
    (mul_le_mul_of_nonneg_right (hl x hx) (mul_self_nonneg _))

end Level

end BoundaryControl.Proof.Spectrum
