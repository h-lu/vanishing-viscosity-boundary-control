module

public import Solution.ResidualBound

/-! At viscosity d⁵ and spectral width d³ the residual is little-o of the width times the wave norm. -/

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


def height (K : ℝ) := budget K * (2+32*K^2)
def noise (K : ℝ) := height K^2 * (2*K)

theorem noise_nonneg (K : ℝ) (hk : 0 ≤ K) : 0 ≤ noise K := by
  unfold noise
  positivity

theorem exponential_bound (hk : 0 < k) (hb : k ≤ K) (hd : 0 < d) (hs : d ≤ 1)
    (ht : 0 ≤ t) :
    (budget K * (d^5+(d^3)^2+t^2))^2 * Real.exp (-t/(d^5*k/d^3)) ≤
      (height K*d^4)^2 * Real.exp (-t/(2*d^2*k)) := by
  let u := t/(4*d^2*k)
  have hu : 0 ≤ u := by unfold u; positivity
  have hp := hk.trans_le hb
  have he := Real.pow_div_factorial_le_exp u hu 2
  norm_num [Nat.factorial] at he
  have h₁ : t^2 ≤ 32*d^4*K^2 * Real.exp u := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk.le hb 2) (by positivity : 0 ≤ 32*d^4)) (Real.exp_pos _).le)
    have hv := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 32*d^4*k^2)
    apply le_trans _ hv
    unfold u
    field_simp
    linarith
  have h₂ : d^5+(d^3)^2 ≤ 2*d^4 * Real.exp u := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hu))
    have hl := pow_le_pow_of_le_one hd.le hs (show 4 ≤ 5 by decide)
    have hr := pow_le_pow_of_le_one hd.le hs (show 4 ≤ 6 by decide)
    linarith
  have hj : budget K*(d^5+(d^3)^2+t^2) ≤ height K*d^4 * Real.exp u :=
    (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (budget_pos hp).le).trans_eq
      (by unfold height; ring)
  have hK := budget_pos hp
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,mul_assoc,sq (Real.exp _),← Real.exp_add,← Real.exp_add]
  congr 2
  unfold u
  field_simp
  ring

namespace Parameters

variable (H : Parameters L y s k r K a c)
include H


theorem test (B : Band L a c 0) (hh : 0 < h) (η : ℝ) :
    Test L y h (Q L a c h) (center s η) (osc L h y η k r)
      (momentum L h y (tilt η k) (r*I)) (err L h y η k r s (Q L a c h)) := by
  apply cut_test hh H.cut.2
  exact (q_smooth B h).continuousOn

theorem residual_integral (B : Band L a c 0) (hd : 0 < d) (hs : d ≤ 1) :
    (∫ x in y..L, ‖err L (d^5) y (d^3) k r s (Q L a c (d^5)) x‖^2) ≤
      noise K*d^10 := by
  have hk := H.freq
  have ht := H.test B (pow_pos hd 5) (d^3)
  have hi := ((ht.rc.norm.pow 2).mono (Icc_subset_Icc_left H.cut.1.le)).intervalIntegrable_of_Icc
    (μ := volume) H.cut.2.le
  let w := 2*d^2*k
  have hw : 0 < w := by unfold w; positivity
  have hj := ((fall_cont y w).intervalIntegrable (μ := volume) y L).const_mul ((height K*d^4)^2)
  refine le_trans (intervalIntegral.integral_mono_on H.cut.2.le hi hj ?_) ?_
  · intro x hx
    exact (H.point_residual (pow_pos hd 5) (pow_pos hd 3) (pow_le_one₀ hd.le hs) hx).trans
      (exponential_bound hk H.kMax hd hs (sub_nonneg.mpr hx.1))
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((fall_integral L y hw).trans
    (mul_le_mul_of_nonneg_left H.kMax (by positivity : 0 ≤ 2*d^2))) (sq_nonneg _)).trans_eq ?_
  unfold noise
  ring

end Parameters

end BoundaryControl.Proof.Endpoint.Wave
