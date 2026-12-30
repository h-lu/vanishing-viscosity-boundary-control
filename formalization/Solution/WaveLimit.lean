module

public import Solution.WaveSums

/-! Uniform local Poisson estimate at width h^(3/5) before restricting the energy sum. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}


def step (h : ℝ) := h^((5:ℕ):ℝ)⁻¹
def width (h : ℝ) := step h^3

theorem step_pos (hh : 0 < h) : 0 < step h := Real.rpow_pos_of_pos hh _
theorem width_pos (hh : 0 < h) : 0 < width h := pow_pos (step_pos hh) 3
theorem fifth (hh : 0 < h) : step h^5 = h :=
  Real.rpow_inv_natCast_pow hh.le (by decide)

theorem step_zero : Tendsto step (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous step := continuous_id.rpow_const fun _ => .inr (by positivity)
  simpa only [step,Real.zero_rpow (by norm_num : (↑(5:ℕ):ℝ)⁻¹ ≠ 0)] using!
    hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem width_zero : Tendsto width (𝓝[>] 0) (𝓝 0) := by
  simpa using! step_zero.pow 3

def error (K d : ℝ) :=
  d*(K+2*d^2*K^3) + 2*d*noise K + d + 2*d^2*K^3

theorem error_zero (K : ℝ) : Tendsto (error K ∘ step) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (error K) := by unfold error; fun_prop
  simpa [error,Function.comp_def] using! hc.continuousAt.tendsto.comp step_zero

namespace Parameters

variable (H : Parameters L y s k r K a c)
include H


theorem cofinal (B : Band L a c 0) (hh : 0 < h) (hs : step h ≤ 1) :
    ∀ᶠ S : Finset (Level L a c h) in atTop,
     |(∑ i ∈ S, contribution y (shift L h y (width h) k) k s (width h) i)-k| ≤
       error K (step h) := by
  have hp := step_pos hh
  have he := width_pos hh
  have ht := H.test B hh (width h)
  have hi := parseval (B.medium hh) (Ioo_subset_Icc_self H.cut) ht.fc
  have hd := H.small_error B hp hs
  rw [fifth hh] at hd
  have hj : 2*h/width h = 2*step h^2 := by
    rw [width,div_eq_iff (pow_pos hp 3).ne']
    linear_combination -2*fifth hh
  have hn := H.normalization hh he
  rw [hj] at hn
  have hr := Metric.tendsto_nhds.mp (hi.const_mul (width h/h)) _ hp
  filter_upwards [hr] with S hS
  rw [Real.dist_eq] at hS
  have ha := H.sum_estimate B hh he hp hs S
  rw [error,abs_le]
  have hb := mul_le_mul_of_nonneg_left
    (show width h/h*(∫ x in y..L, ‖osc L h y (width h) k r x‖^2) ≤ k+2*step h^2*K^3 from
      by linarith only [(abs_le.mp hn).2]) hp.le
  change (2/step h)/(h*width h) * (∫ x in y..L, ‖err L h y (width h) k r s (Q L a c h) x‖^2) ≤
      2*step h*noise K at hd
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_lt.mp hS).1,
    (abs_lt.mp hS).2,(abs_le.mp hn).1,(abs_le.mp hn).2,hb,hd,
    mul_le_mul_of_nonneg_left H.kMax hp.le]

end Parameters

end BoundaryControl.Proof.Endpoint.Wave
