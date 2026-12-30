module

public import Solution.SpectralSum
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Localized smooth tests for the resolvent diagonal. The rounded distance has the same Lipschitz bound as distance. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

variable {y k M : ℝ}

def radius (h x y : ℝ) := Real.sqrt ((y-x)^2 + h^4)

def envelope (k h x y : ℝ) := Real.exp (-k * |y-x| / h)

def seed (k h x y : ℝ) := Real.exp (-k * radius h x y / h)

def spike (k h x : ℝ) (χ : ℝ → ℝ) (y : ℝ) := χ y * seed k h x y

theorem radius_pos (hh : 0 < h) (x y : ℝ) : 0 < radius h x y := by
  unfold radius
  positivity

theorem dist_le_radius (h x y : ℝ) : |y-x| ≤ radius h x y :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))

theorem radius_deriv (hh : 0 < h) (x y : ℝ) :
    HasDerivAt (radius h x) ((y-x)/radius h x y) y := by
  have H := ((((hasDerivAt_id' y).sub_const x).pow 2).add_const (h^4)).sqrt
    (show (y-x)^2+h^4 ≠ 0 by positivity)
  convert H using 1
  · rfl
  simp only [radius,Pi.pow_apply]
  norm_num
  ring

theorem seed_contDiff (hh : 0 < h) (k x : ℝ) : ContDiff ℝ 2 (seed k h x) :=
  ((contDiff_const.mul ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
    (fun y => show (y-x)^2+h^4 ≠ 0 by positivity))).div_const h).exp

theorem seed_le (hh : 0 < h) (hk : 0 < k) (x y : ℝ) :
    seed k h x y ≤ envelope k h x y :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (dist_le_radius h x y) (neg_nonpos.mpr hk.le)) hh.le)

theorem seed_center (hh : 0 < h) (k x : ℝ) :
    seed k h x x = Real.exp (-k*h) := by
  rw [seed,radius,sub_self,zero_pow (by norm_num : 2 ≠ 0),zero_add,show h^4 = (h^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
  congr 1
  field_simp

theorem seed_grad (hh : 0 < h) (hk : 0 < k) (x y : ℝ) :
    h * |deriv (seed k h x) y| ≤ k * seed k h x y := by
  have hd : HasDerivAt (seed k h x)
      (seed k h x y * (-k * ((y-x)/radius h x y) / h)) y :=
    (((radius_deriv hh x y).const_mul (-k)).div_const h).exp
  have hp : 0 < seed k h x y := Real.exp_pos _
  have hr := radius_pos hh x y
  rw [hd.deriv,abs_mul,abs_of_pos hp,abs_div,abs_mul,abs_neg,abs_of_pos hk,abs_div,
    abs_of_pos hr, abs_of_pos hh]
  calc
    _ = k * seed k h x y * (|y-x|/radius h x y) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (mul_pos hk hp).le
      ((div_le_one hr).mpr (dist_le_radius h x y))

theorem spike_grad {χ : ℝ → ℝ} (hh : 0 < h) (hk : 0 < k)
    (hd : DifferentiableAt ℝ χ y) (hf : |χ y| ≤ 1)
    (hb : |deriv χ y| ≤ M) (x : ℝ) :
    h * |deriv (spike k h x χ) y| ≤ (k + h*M) * envelope k h x y := by
  have he := (seed_contDiff hh k x).differentiable (by decide) y
  have hs : 0 < seed k h x y := Real.exp_pos _
  have hM : 0 ≤ M := (abs_nonneg _).trans hb
  rw [show spike k h x χ = χ * seed k h x from rfl,
    deriv_mul hd he]
  calc
    _ ≤ h * (M * seed k h x y + |deriv (seed k h x) y|) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply le_trans (abs_add_le _ _)
      rw [abs_mul,abs_mul,abs_of_pos hs]
      exact add_le_add (mul_le_mul_of_nonneg_right hb hs.le)
        (mul_le_of_le_one_left (abs_nonneg _) hf)
    _ ≤ (k + h*M) * seed k h x y := by linarith [seed_grad hh hk x y]
    _ ≤ _ := mul_le_mul_of_nonneg_left (seed_le hh hk _ _) (by positivity)

theorem envelope_cont (k h x : ℝ) : Continuous (envelope k h x) :=
  Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const).abs).div_const _)

theorem envelope_integral (hk : 0 < k) (hh : 0 < h) (hx : x ∈ Icc 0 L) :
    (∫ y, envelope k h x y ^ 2 ∂dx L) ≤ h / k := by
  let f := fun y => envelope k h x y ^ 2
  have hf : Continuous f := (envelope_cont _ _ _).pow 2
  have ho {r s m : ℝ} (hrs : r ≤ s) (hm : m = 1 ∨ m = -1)
      (he : ∀ y ∈ Ioo r s, |y-x| = m * (y-x)) :
      (∫ y in r..s, f y) = (-m*h/(2*k)) * (f s - f r) := by
    let F := fun y => (-m*h/(2*k)) * f y
    have hd (y : ℝ) (hy : y ∈ Ioo r s) : HasDerivAt F (f y) y := by
      let g := fun z => Real.exp (-k * (m * (z-x)) / h)
      have hg := ((((((hasDerivAt_id' y).sub_const x).const_mul m).const_mul (-k)).div_const h).exp.pow 2).const_mul
        (-m*h/(2*k))
      have heq : F =ᶠ[𝓝 y] fun z => (-m*h/(2*k)) * (g z)^2 := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        simp only [F,f,envelope,he z hz,g]
      apply HasDerivAt.congr_of_eventuallyEq _ heq
      convert hg using 1
      simp only [f,envelope,he y hy]
      rcases hm with rfl|rfl <;> norm_num <;> field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs
      (continuous_const.mul hf).continuousOn hd (hf.intervalIntegrable _ _)]
    simp only [Pi.mul_apply]
    ring
  rw [integral_dx (hx.1.trans hx.2),← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x L)]
  rw [ho hx.1 (Or.inr rfl) (fun _ hy => by rw [abs_of_neg (sub_neg.mpr hy.2),neg_one_mul]),
      ho hx.2 (Or.inl rfl) (fun _ hy => by rw [abs_of_pos (sub_pos.mpr hy.1),one_mul])]
  have he : f x = 1 := by simp [f,envelope]
  rw [he]
  have h₀ : 0 ≤ f 0 := sq_nonneg _
  have hL : 0 ≤ f L := sq_nonneg _
  field_simp
  nlinarith

end BoundaryControl.Proof.Spectrum
