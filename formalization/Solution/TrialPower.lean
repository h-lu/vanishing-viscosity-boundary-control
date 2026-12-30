module

public import Solution.EdgeCut

/-! Uniform integrated energy of the localized Dirichlet trial. Constants are independent of the energy shift. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x z δ : ℝ} {a c u v : ℝ → ℝ}

variable {y k : ℝ}

theorem envelope_one (hk : 0 < k) (hh : 0 < h) (x y : ℝ) : envelope k h x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (abs_nonneg _)) hh.le)

theorem envelope_l1 (hk : 0 < k) (hh : 0 < h) (hx : x ∈ Icc 0 L) :
    (∫ y, envelope k h x y ∂dx L) ≤ 2*h/k := by
  calc
    _ = ∫ y, envelope (k/2) h x y ^ 2 ∂dx L := by
      apply integral_congr_ae
      filter_upwards with y
      rw [envelope,envelope,sq,← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := (envelope_integral (half_pos hk) hh hx).trans_eq (by ring)

theorem first_moment (hk : 0 < k) (hh : 0 < h) (x y : ℝ) :
    |y-x| * envelope k h x y ^ 2 ≤ (h/k) * envelope k h x y := by
  have he := Real.add_one_le_exp (k*|y-x|/h)
  have hp : 0 < envelope k h x y := Real.exp_pos _
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [envelope,neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hk]
  linarith [(div_le_iff₀ hh).mp ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans he)]

namespace Band

variable (B : Band L a c δ)

def κ (L : ℝ) (a : ℝ → ℝ) (δ : ℝ) := Real.sqrt (m L a + δ)

def R := B.N * ((κ L a δ)⁻¹ + 1)
def J := B.R * 2 / κ L a δ

include B in
theorem κ_pos : 0 < κ L a δ := Real.sqrt_pos_of_pos B.low

include B in
theorem κ_le (hz : δ ≤ z) (hx : x ∈ Icc 0 L) : κ L a δ ≤ root a z x :=
  Real.sqrt_le_sqrt (add_le_add (m_le B.ha.continuousOn hx) hz)

theorem r_pos : 0 < B.R := mul_pos B.npos (add_pos (inv_pos.mpr B.κ_pos) zero_lt_one)
theorem j_pos : 0 < B.J := div_pos (mul_pos B.r_pos (by norm_num)) B.κ_pos

theorem V_diff (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |V a y - V a x| ≤ B.N * |y-x| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := D L (V a))
    (fun u hu => ((V_smooth B.ha).differentiableOn (by simp) u hu).hasDerivWithinAt)
    (fun u hu => (Real.norm_eq_abs _).trans_le (B.V_bound _ hu)) hx hy

theorem trial_power (hh : 0 < h) (hz : δ ≤ z) (hx : x ∈ Icc 0 L)
    (hy : y ∈ Ioo 0 L) :
    let k := root a z x
    let f := trial L (κ L a δ) k h x
    power L a c h z f y ≤
      2*k^2 * envelope k h x y ^ 2 + h*B.R * envelope k h x y := by
  intro k f
  have hk : κ L a δ ≤ k := B.κ_le hz hx
  have hp := B.κ_pos.trans_le hk
  have hn := B.npos
  have hy' := Ioo_subset_Icc_self hy
  have hs := trial_le B.κ_pos hh hk hy' x
  have hd := trial_grad B.κ_pos hh hk hy' x
  have hv : Q L a c h y + z ≤ k^2 + B.N * (|y-x|+h) := by
    have he := B.low.trans_le (add_le_add (m_le B.ha.continuousOn hx) hz)
    rw [Q, show k^2 = V a x + z from Real.sq_sqrt he.le]
    linarith [(abs_le.mp (B.V_diff hx hy')).2,
      mul_le_mul_of_nonneg_left (abs_le.mp (B.W_bound y hy')).2 hh.le]
  have hm := pow_le_pow_left₀ (mul_nonneg hh.le (abs_nonneg _)) hd 2
  rw [mul_pow,sq_abs,← mul_pow,mul_pow k] at hm
  have he : 0 ≤ envelope k h x y := (Real.exp_pos _).le
  have hb := mul_le_mul hv (sq_le_sq.mpr (hs.trans (le_abs_self _))) (sq_nonneg _)
    (by positivity)
  rw [power,D_eq f hy]
  apply le_trans (add_le_add hm hb)
  have h₁ := (first_moment hp hh x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hh.le B.κ_pos hk) he)
  have h₂ := pow_le_of_le_one he (envelope_one hp hh x y) (by decide : (2:ℕ) ≠ 0)
  unfold R
  simp only [div_eq_mul_inv] at h₁
  linarith [mul_le_mul_of_nonneg_left h₁ hn.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hn hh).le]

theorem trial_energy (hh : 0 < h) (hz : δ ≤ z) (hx : x ∈ Icc 0 L) :
    let k := root a z x
    let f := trial L (κ L a δ) k h x
    eForm L a c h z f ≤ h * (2*k + h*B.J) := by
  intro k f
  have hk : κ L a δ ≤ k := B.κ_le hz hx
  have hp := B.κ_pos.trans_le hk
  have hi := (envelope_cont k h x).continuousOn (s := Icc 0 L)
  have h₁ : Integrable (fun y => 2*k^2 * envelope k h x y^2) (dx L) :=
    (integrable_dx (hi.pow 2)).const_mul _
  have h₂ := (integrable_dx hi).const_mul (h*B.R)
  have hf : Smooth L f := (trial_smooth hh _ _ _ _).contDiffOn
  rw [← power_integral (B.medium hh) hf z]
  have hm := integral_mono_ae (integrable_dx (power_cont (B.medium hh) hf z)) (h₁.add h₂)
    ((ae_Ioo L).mono fun y hy => B.trial_power hh hz hx hy)
  apply le_trans hm
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (envelope_integral hp hh hx)
      (by positivity)) (mul_le_mul_of_nonneg_left ((envelope_l1 hp hh hx).trans
        (div_le_div_of_nonneg_left (by positivity) B.κ_pos hk)) (mul_pos hh B.r_pos).le))
  have := B.κ_pos
  unfold J
  exact le_of_eq (by field_simp)

end Band

end BoundaryControl.Proof.Spectrum
