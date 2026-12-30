module

public import Solution.SlitKernel

/-! Absorbing the two inverse smoothing factors into the spare physical duration on the whole closing sector. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {σ K : ℝ} {z : ℂ}
open Contour

variable {d σ γ X τ : ℝ} {ζ : ℂ}
open Bend


theorem smooth_damping {w : ℂ} (hr : 0 < r) (hτ : 0 < τ) (hκ : 0 < K)
    (hs : 0 < s) (hw : r*s ≤ w.re) (hw' : r ≤ w.re) (hu : ‖w‖ ≤ K*s)
    (hh : 0 < h) (hh' : h ≤ 1) :
    ‖damp (τ/h) w‖ * ‖smooth w‖⁻¹^2 ≤ (K/(1-Real.exp (-r))/(τ*r/2))^2 := by
  have h₁ := smooth_inverse hr hw'
  have hx := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  rw [norm_inv] at h₁
  have h₂ : ‖smooth w‖⁻¹ ≤ K/(1-Real.exp (-r))/(τ*r/2) * Real.exp (w.re*(τ/h)/2) := by
    apply h₁.trans
    apply (div_le_div_of_nonneg_right hu hx.le).trans
    rw [show K*s/(1-Real.exp (-r)) = (K/(1-Real.exp (-r))/(τ*r/2))*(τ*r/2*s)
      by field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hw hτ.le
    have h₄ := le_div_iff₀' hh |>.mpr
      (mul_le_of_le_one_left (mul_pos (mul_pos hτ hr) hs).le hh' |>.trans
        (show τ*r*s ≤ w.re*τ by linarith))
    rw [mul_div_assoc] at h₄
    linarith [Real.add_one_le_exp (w.re*(τ/h)/2)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2)
    (norm_nonneg _)).trans_eq
  rw [damp_norm,mul_pow,mul_left_comm,sq (Real.exp _),← Real.exp_add,← Real.exp_add,
    show -w.re*(τ/h)+(w.re*(τ/h)/2+w.re*(τ/h)/2) = 0 by ring,
    Real.exp_zero,mul_one]

theorem energy_cone (hΩ : 0 < Ω) (hd : 1 < d) :
    ∃ r : ℝ, 0 < r ∧ ∀ ζ : ℂ, d ≤ ζ.re →
      r*ζ.re ≤ (energy Ω ζ).re ∧ r ≤ (energy Ω ζ).re := by
  let r := Ω/2*((d-1)/d)
  have hd' := zero_lt_one.trans hd
  have hr : 0 < r := mul_pos (half_pos hΩ) (div_pos (sub_pos.mpr hd) hd')
  refine ⟨r,hr,fun ζ hz => ?_⟩
  have he : r*ζ.re ≤ (energy Ω ζ).re := by
    apply le_trans _ (Bend.energy_lower hΩ (hd.trans_le hz))
    unfold r
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (half_pos hΩ).le
    rw [div_mul_eq_mul_div,div_le_iff₀ hd']
    linarith
  exact ⟨he,(le_mul_of_one_le_right hr.le (hd.le.trans hz)).trans he⟩

def kernelFactor (Ω τ r : ℝ) := Ω*(2*Ω/(1-Real.exp (-r))/(τ*r/2))^2*2*r⁻¹

theorem kernelFactor_pos (hΩ : 0 < Ω) (hτ : 0 < τ) (hr : 0 < r) :
    0 < kernelFactor Ω τ r := by
  have hx := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  unfold kernelFactor
  positivity

end BoundaryControl.Proof.Short
