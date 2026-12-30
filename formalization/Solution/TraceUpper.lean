module

public import Solution.Band

/-! Two one-sided completions of the square give the sharp leading upper bound on all partial traces. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x z δ : ℝ} {a c u v : ℝ → ℝ}

theorem double_point {f g w : ℝ → ℝ} (hx : x ∈ Icc 0 L) (hl : f 0 = 0) (hr : f L = 0)
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hw : ContinuousOn w (Icc 0 L)) (hd : ∀ y ∈ Ioo 0 L, HasDerivAt f (w y) y)
    (hb : ∀ y ∈ Icc 0 L, |w y| ≤ g y) : 2*f x ≤ ∫ y, g y ∂dx L := by
  have hi {r s : ℝ} (hl : 0 ≤ r) (hr : s ≤ L) (h : r ≤ s) :
      |f s - f r| ≤ ∫ y in r..s, g y := by
    have he := Icc_subset_Icc hl hr
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (hf.mono he)
      (fun _ hy => hd _ (Ioo_subset_Ioo hl hr hy)) ((hw.mono he).intervalIntegrable_of_Icc h),
      ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le h
      (Eventually.of_forall fun y hy => (Real.norm_eq_abs _).trans_le
        (hb _ (he (Ioc_subset_Icc_self hy)))) ((hg.mono he).intervalIntegrable_of_Icc h)
  have h₁ := hi le_rfl hx.2 hx.1
  have h₂ := hi hx.1 le_rfl hx.2
  rw [hl,sub_zero] at h₁
  rw [hr,zero_sub,abs_neg] at h₂
  rw [integral_dx (hx.1.trans hx.2),← intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    ((hg.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)]
  linarith [le_abs_self (f x)]

private theorem algebra {a b q d w h C k r : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hq : k ≤ q) (he : q = r^2 + h*w)
    (hd : |d| + |w| ≤ C*k) :
    |h * (d*a^2 + r*(2*a*b))| ≤ (1+h*C)*((h*b)^2 + q*a^2) := by
  have hm : h * (|d| + |w|)*a^2 ≤ h*C*((h*b)^2 + q*a^2) := by
    calc
      _ ≤ h*(C*q)*a^2 := by
        gcongr
        exact hd.trans (mul_le_mul_of_nonneg_left hq hC)
      _ ≤ _ := by linarith [mul_nonneg (mul_nonneg hh.le hC) (sq_nonneg (h*b))]
  rw [abs_le]
  constructor
  · nlinarith only [hm, sq_nonneg (h*b+r*a),
      mul_nonneg hh.le (mul_nonneg (show 0 ≤ |w|+w from by linarith [neg_le_abs w])
        (sq_nonneg a)),mul_nonneg hh.le (mul_nonneg (show 0 ≤ |d|+d from by
          linarith [neg_le_abs d]) (sq_nonneg a)),congrArg (· * a^2) he]
  · nlinarith only [hm, sq_nonneg (h*b-r*a),
      mul_nonneg hh.le (mul_nonneg (show 0 ≤ |w|+w from by linarith [neg_le_abs w])
        (sq_nonneg a)),mul_nonneg hh.le (mul_nonneg (sub_nonneg.mpr (le_abs_self d))
        (sq_nonneg a)),congrArg (· * a^2) he]

namespace Band

variable (B : Band L a c δ)

theorem point_upper (hh : 0 < h) (hb : ∀ y ∈ Icc 0 L, gap L a δ ≤ Q L a c h y + δ)
    (hz : δ ≤ z) (hu : Smooth L u) (hl : u 0 = 0) (hr : u L = 0)
    (hx : x ∈ Icc 0 L) :
    2 * (h * (root a z x * u x ^ 2)) ≤ (1+h*B.C) * eForm L a c h z u := by
  have H := B.medium hh
  let r := root a z
  let d := fun y => D L (V a) y / (2*r y)
  have hc : ContinuousOn r (Icc 0 L) :=
    (root_smooth B.ha (B.shifted hz)).continuousOn
  have hd : ContinuousOn d (Icc 0 L) := (D_cont B.hL
    ((V_smooth B.ha).of_le (by simp))).div (continuousOn_const.mul hc)
      fun y hy => (mul_pos (by norm_num) (root_pos B.ha.continuousOn (B.shifted hz) hy)).ne'
  let w := fun y => h * (d y*u y^2 + r y*(2*u y*D L u y))
  have hw : ContinuousOn w (Icc 0 L) :=
    continuousOn_const.mul ((hd.mul (hu.continuousOn.pow 2)).add
      (hc.mul ((continuousOn_const.mul hu.continuousOn).mul (D_cont B.hL hu))))
  rw [← power_integral H hu,← integral_const_mul]
  apply double_point (f := fun y => h*(r y*u y^2)) hx (by simp [hl]) (by simp [hr])
    (continuousOn_const.mul (hc.mul (hu.continuousOn.pow 2)))
    (continuousOn_const.mul (power_cont H hu z)) hw
  · intro y hy
    have he := ((root_deriv B.ha (B.shifted hz) hy).mul ((D_at hu hy).pow 2)).const_mul h
    simpa only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using! he
  · intro y hy
    apply algebra (w := W L a c y) hh B.cpos.le ((hb y hy).trans (add_le_add_right hz _))
    · have he : 0 < V a y + z :=
        (B.shifted hz).trans_le (add_le_add_left (m_le B.ha.continuousOn hy) _)
      dsimp [Q,r,root]
      rw [Real.sq_sqrt he.le]
      ring
    · rw [C,div_mul_cancel₀ _ B.gap_pos.ne']
      exact B.derivative_bound hz hy

theorem χ_upper (hh : 0 < h) (hb : ∀ y ∈ Icc 0 L, gap L a δ ≤ Q L a c h y + δ)
    (S : Finset (Level L a c h)) (hz : δ ≤ z) (hx : x ∈ Icc 0 L) :
    χ S z x ≤ (1+h*B.C) * rootInv a z x := by
  have H := B.medium hh
  have hp (i : Level L a c h) : 0 < i.energy+z := by
    have he := i.energy_lower H (μ := gap L a δ - δ)
      (fun y hy => sub_le_iff_le_add.mpr (hb y hy))
    linarith [B.gap_pos]
  obtain ⟨f,hf,hl,hr,he,he'⟩ := χ_test S H hp x
  have hb' := B.point_upper hh hb hz hf hl hr hx
  rw [he,he'] at hb'
  have h₁ := root_pos B.ha.continuousOn (B.shifted hz) hx
  rcases (χ_nonneg S hh hp x).eq_or_lt with hq|hq
  · rw [← hq,rootInv]
    have := B.cpos
    positivity
  rw [rootInv,← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 2 * root a z x)]
  apply le_of_mul_le_mul_right _ (mul_pos hh hq)
  linarith

theorem weight_upper (hh : 0 < h) (hb : ∀ y ∈ Icc 0 L, gap L a δ ≤ Q L a c h y + δ)
    (S : Finset (Level L a c h)) (hz : δ ≤ z) :
    weight S z ≤ (1+h*B.C) * trace L a z := by
  rw [← χ_integral,trace,← integral_const_mul]
  apply integral_mono_ae (integrable_dx (χ_cont S z))
    ((integrable_dx (rootInv_cont B.ha.continuousOn (B.shifted hz))).const_mul _)
  filter_upwards [ae_Icc L] with x hx using B.χ_upper hh hb S hz hx

end Band

end BoundaryControl.Proof.Spectrum
