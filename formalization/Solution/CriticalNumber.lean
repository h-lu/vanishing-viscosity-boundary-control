module

public import Solution.ModelContinuous

/-! A strictly positive finite candidate for the critical norm, expressed through a supremum only on the test space. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}


def values := {v : ℝ | ∃ g ∈ tests, g ≠ 0 ∧ v = power model g/‖g‖^2}
def fraction := sSup values

theorem admissible_sample : power model (kernel 1)/‖kernel 1‖^2 ∈ values := by
  refine ⟨kernel 1,kernel_test one_pos,?_,rfl⟩
  intro h
  have he := kernel_norm_sq (s := 1) zero_lt_one
  rw [h,norm_zero] at he
  norm_num at he

theorem fraction_bound : ∀ v ∈ values, v ≤ 3/4 := by
  rintro v ⟨g,_,h,rfl⟩
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h))).mpr (contraction _)

theorem fraction_pos : 0 < fraction := by
  have ht : 0 < ‖kernel 1‖^2 := by rw [kernel_norm_sq zero_lt_one]; norm_num
  exact (div_pos model_positive ht).trans_le (le_csSup ⟨3/4,fraction_bound⟩ admissible_sample)

theorem fraction_lt : fraction < 1 :=
  lt_of_le_of_lt (csSup_le ⟨_,admissible_sample⟩ fraction_bound) (by norm_num)

theorem fraction_upper (hg : g ∈ tests) : power model g ≤ fraction*‖g‖^2 := by
  by_cases hz : g = 0
  · simpa [hz] using contraction g
  rw [← div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  exact le_csSup (s := values) ⟨3/4,fraction_bound⟩ ⟨g,hg,hz,rfl⟩

def critical (A : ℝ) := Real.sqrt (fraction/(A*(1-fraction)))

theorem critical_pos (hA : 0 < A) : 0 < critical A :=
  Real.sqrt_pos_of_pos (div_pos fraction_pos (mul_pos hA (sub_pos.mpr fraction_lt)))

theorem critical_sq (hA : 0 < A) : critical A ^ 2 * (A*(1-fraction)) = fraction := by
  have hp := mul_pos hA (sub_pos.mpr fraction_lt)
  rw [critical,Real.sq_sqrt (div_pos fraction_pos hp).le,div_mul_cancel₀ _ hp.ne']

theorem above_critical (hA : 0 < A) (hK : critical A < K) :
    ∃ ε : ℝ, 0 < ε ∧ (1+A*K^2)*(fraction+ε) < A*K^2 := by
  have he : (1+A*K^2)*fraction < A*K^2 := by
    have hu := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hK (critical_pos hA).le
      (by norm_num : (2:ℕ) ≠ 0)) (mul_pos hA (sub_pos.mpr fraction_lt))
    linarith only [critical_sq hA,hu]
  have hx : 0 < 1+A*K^2 := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀' hx).mpr he)
  refine ⟨r-fraction,sub_pos.mpr hr,?_⟩
  rw [add_sub_cancel]
  exact (lt_div_iff₀' hx).mp hr'

theorem below_critical (hA : 0 < A) (hK : 0 ≤ K) (ht : K < critical A) :
    ∃ g ∈ tests, A*K^2*(‖g‖^2-power model g) < power model g := by
  have he : A*K^2 < (1+A*K^2)*fraction := by
    have hu := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht hK
      (by norm_num : (2:ℕ) ≠ 0)) (mul_pos hA (sub_pos.mpr fraction_lt))
    linarith only [critical_sq hA,hu]
  have hx : 0 < 1+A*K^2 := by positivity
  obtain ⟨r,⟨g,hg,hg',rfl⟩,hr⟩ := exists_lt_of_lt_csSup ⟨_,admissible_sample⟩
    ((div_lt_iff₀' hx).mpr he)
  rw [div_lt_div_iff₀ hx (sq_pos_of_pos (norm_pos_iff.mpr hg'))] at hr
  exact ⟨g,hg,by linarith only [hr]⟩

end BoundaryControl.Proof.Critical
