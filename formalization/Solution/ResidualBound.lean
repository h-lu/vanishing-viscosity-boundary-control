module

public import Solution.WaveParameters

/-! A quadratic pointwise bound for the Green identity residual with the exact exponential envelope. -/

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

namespace Parameters

variable (H : Parameters L y s k r K a c)
include H


theorem pos : 0 < K := zero_lt_one.trans_le H.one

theorem shift_bound (hh : 0 < h) (he : 0 < η) :
    0 < shift L h y η k ∧ shift L h y η k ≤ (η+h)*K := by
  have hk := H.freq
  have hl := sub_pos.mpr H.cut.2
  unfold shift
  refine ⟨by positivity,?_⟩
  rw [add_mul]
  simpa only [mul_one_div] using add_le_add (mul_le_mul_of_nonneg_left H.kMin he.le)
    (mul_le_mul_of_nonneg_left H.inv hh.le)

theorem point_residual (hh : 0 < h) (he : 0 < η) (hz : η ≤ 1) (hx : x ∈ Icc y L) :
    ‖err L h y η k r s (Q L a c h) x‖^2 ≤
      (budget K*(h+η^2+(x-y)^2))^2 * fall y (h*k/η) x := by
  have hf := H.freq
  have hy := H.cut
  have hc := H.pos
  have hb := term_bound hh he hf H.exactK H.linear hc H.rMax H.kMin (H.taylor h hh x hx)
  have ht := slope_bound he hz hf H.kMax H.rMax H.kMin (t := x-y)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hy.1,hx.2,H.size])
  have hi : ‖2*(h:ℂ)/((L-y:ℝ):ℂ)‖ ≤ 2*h*K := by
    rw [norm_div,norm_mul,norm_ofNat,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hh,abs_of_pos (sub_pos.mpr hy.2)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left H.inv (by positivity : 0 ≤ 2*h)
  rw [err,residue,norm_mul,mul_pow,norm_beam _ _ _ hh he hf]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_bound hy.2 hx).1]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (taper_bound hy.2 hx).2).trans hb)
    (mul_le_mul hi ht (norm_nonneg _) (by positivity))).trans ?_
  unfold budget
  linarith only [mul_nonneg (show 0 ≤ 2*K*K*(2+K) by positivity)
    (add_nonneg (sq_nonneg η) (sq_nonneg (x-y)))]

end Parameters

end BoundaryControl.Proof.Endpoint.Wave
