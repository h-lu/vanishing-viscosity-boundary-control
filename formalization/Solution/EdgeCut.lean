module

public import Solution.Spike
public import Solution.ShiftedDensity

/-! An exponential edge cutoff with no loss in the leading derivative bound. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x z δ : ℝ} {a c u v : ℝ → ℝ}

variable {κ k y : ℝ}

def edge (κ h y : ℝ) := Real.exp (-κ*y/h)
def cut (L κ h y : ℝ) := (1-edge κ h y)*(1-edge κ h (L-y))
def trial (L κ k h x y : ℝ) := cut L κ h y * seed k h x y

theorem edge_pos (κ h y : ℝ) : 0 < edge κ h y := Real.exp_pos _
theorem edge_le_one (hκ : 0 < κ) (hh : 0 < h) (hy : 0 ≤ y) : edge κ h y ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hy) hh.le)
theorem cut_bounds (hκ : 0 < κ) (hh : 0 < h) (hy : y ∈ Icc 0 L) :
    0 ≤ cut L κ h y ∧ cut L κ h y ≤ 1 := by
  have h₁ := sub_nonneg.mpr (edge_le_one hκ hh hy.1)
  have h₂ := sub_nonneg.mpr (edge_le_one hκ hh (sub_nonneg.mpr hy.2))
  exact ⟨mul_nonneg h₁ h₂, (mul_le_of_le_one_right h₁
    (sub_le_self _ (edge_pos _ _ _).le)).trans (sub_le_self _ (edge_pos _ _ _).le)⟩

theorem cut_smooth (L κ h : ℝ) : ContDiff ℝ 2 (cut L κ h) :=
  (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const h).exp).mul
    (contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const h).exp)

theorem cut_d (L κ h y : ℝ) :
    HasDerivAt (cut L κ h) (κ/h * (edge κ h y - edge κ h (L-y))) y := by
  have h₁ := (((hasDerivAt_id' y).const_mul (-κ)).div_const h).exp.const_sub 1
  have h₂ := ((((hasDerivAt_id' y).const_sub L).const_mul (-κ)).div_const h).exp.const_sub 1
  convert h₁.mul h₂ using 1
  · rfl
  unfold edge
  ring

theorem cut_grad (hκ : 0 < κ) (hh : 0 < h) (hy : y ∈ Icc 0 L) :
    h * |deriv (cut L κ h) y| ≤ κ * (1 - cut L κ h y) := by
  have h₁ := edge_le_one hκ hh hy.1
  have h₂ := edge_le_one hκ hh (sub_nonneg.mpr hy.2)
  rw [(cut_d _ _ _ _).deriv,abs_mul,abs_of_pos (div_pos hκ hh),
    ← mul_assoc,mul_div_cancel₀ _ hh.ne']
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [cut,abs_le]
  constructor
  · nlinarith [(edge_pos κ h y).le]
  · nlinarith [(edge_pos κ h (L-y)).le]

theorem trial_smooth (hh : 0 < h) (L κ k x : ℝ) :
    ContDiff ℝ 2 (trial L κ k h x) := (cut_smooth L κ h).mul (seed_contDiff hh k x)

theorem trial_left (L κ k h x : ℝ) : trial L κ k h x 0 = 0 := by simp [trial,cut,edge]
theorem trial_right (L κ k h x : ℝ) : trial L κ k h x L = 0 := by simp [trial,cut,edge]

theorem trial_le (hκ : 0 < κ) (hh : 0 < h) (hk : κ ≤ k) (hy : y ∈ Icc 0 L) (x : ℝ) :
    |trial L κ k h x y| ≤ envelope k h x y := by
  have hc := cut_bounds hκ hh hy
  rw [trial,abs_mul,abs_of_nonneg hc.1,abs_of_pos (show 0 < seed k h x y from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hc.2).trans
    (seed_le hh (hκ.trans_le hk) x y)

theorem trial_grad (hκ : 0 < κ) (hh : 0 < h) (hk : κ ≤ k)
    (hy : y ∈ Icc 0 L) (x : ℝ) :
    h * |deriv (trial L κ k h x) y| ≤ k * envelope k h x y := by
  have hk' := hκ.trans_le hk
  have hs : 0 < seed k h x y := Real.exp_pos _
  have hc := cut_bounds hκ hh hy
  have h₁ := (cut_grad hκ hh hy).trans (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hc.2))
  have h₂ := seed_grad hh hk' x y
  rw [show trial L κ k h x = cut L κ h * seed k h x from rfl,
    deriv_mul (cut_d _ _ _ _).differentiableAt ((seed_contDiff hh k x).differentiable
      (by decide) y)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (seed_le hh hk' x y) hk'.le)
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hh.le)
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg hc.1]
  linarith [mul_le_mul_of_nonneg_right h₁ hs.le,mul_le_mul_of_nonneg_left h₂ hc.1]

theorem trial_center (hκ : 0 < κ) (hh : 0 < h) (hk : κ ≤ k) (hx : x ∈ Icc 0 L) :
    1 - 2*(edge κ h x + edge κ h (L-x) + k*h) ≤ trial L κ k h x x ^ 2 := by
  have hc := cut_bounds hκ hh hx
  have hk' := hκ.trans_le hk
  have ha : 1 - edge κ h x - edge κ h (L-x) ≤ cut L κ h x := by
    unfold cut
    nlinarith [mul_pos (edge_pos κ h x) (edge_pos κ h (L-x))]
  have he : 1-k*h ≤ Real.exp (-k*h) := by linarith [Real.add_one_le_exp (-k*h)]
  have hb : 1-(edge κ h x + edge κ h (L-x) + k*h) ≤ trial L κ k h x x := by
    rw [trial,seed_center hh]
    linarith [mul_le_mul_of_nonneg_left he hc.1,
      mul_le_mul_of_nonneg_right hc.2 (mul_pos hk' hh).le]
  linarith [sq_nonneg (trial L κ k h x x - 1)]

end BoundaryControl.Proof.Spectrum
