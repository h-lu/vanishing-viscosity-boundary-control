module

public import Solution.PhaseWave

/-! Uniform residual bounds before integration. The first-order term of the real potential cancels. -/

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


def budget (K : ℝ) := K+2*K^2+2*K*K*(2+K)+K

theorem budget_pos (hK : 0 < K) : 0 < budget K := by unfold budget; positivity

theorem term_bound {Q w v : ℝ} (hh : 0 < h) (he : 0 < η) (hk : 0 < k)
    (hs : k^2 = s-v) (hw : 2*k*r = -w) (hK : 0 < K)
    (hr : |r| ≤ K) (hi : 1/(2*k) ≤ K)
    (ht : |Q-v-w*t| ≤ K*(h+t^2)) :
    ‖defect h η k r s Q t‖ ≤ (K+2*K^2+K)*(h+η^2+t^2) := by
  obtain ⟨h₁,h₂⟩ := defect_parts hk hs hw h η Q t
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [h₁,h₂]
  have ha : (η/(2*k))^2 ≤ η^2*K^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_eq_mul_inv]
    simpa [one_div] using mul_le_mul_of_nonneg_left hi he.le
  have hb : (r*t)^2 ≤ K^2*t^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hr.trans (le_abs_self _))) (sq_nonneg _)
  have hc : |2*(η/(2*k))*(r*t)| ≤ (η/(2*k))^2+(r*t)^2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (η/(2*k)+r*t),sq_nonneg (η/(2*k)-r*t)]
  apply (add_le_add (abs_add_le _ _) (abs_sub _ _)).trans
  refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
  rw [abs_of_nonneg (sq_nonneg (η/(2*k))),abs_of_nonneg (sq_nonneg (r*t)),abs_mul h r,abs_of_pos hh]
  linarith only [ht,ha,hb,hc,mul_le_mul_of_nonneg_left hr hh.le,
    mul_nonneg hK.le (sq_nonneg η),mul_nonneg hK.le (sq_nonneg t),
    mul_nonneg (sq_nonneg K) hh.le]

theorem slope_bound (he : 0 < η) (hs : η ≤ 1) (hk : 0 < k)
    (hm : k ≤ K) (hr : |r| ≤ K) (hi : 1/(2*k) ≤ K) (ht : |t| ≤ K) :
    ‖phaseD (tilt η k) (r*I) t‖ ≤ K*(2+K) := by
  rw [tilt_formula]
  apply (norm_add_le _ _).trans
  rw [norm_real,Real.norm_eq_abs,neg_div,abs_neg,abs_of_pos (by positivity : 0 < η/(2*k)),
    norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  rw [abs_mul,abs_of_pos hk]
  linarith only [hm,(div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2*k)).trans hi,
    mul_le_mul hr ht (abs_nonneg _) (hk.le.trans hm)]

end BoundaryControl.Proof.Endpoint.Wave
