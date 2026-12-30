module

public import Solution.WaveEnergy

/-! Cancellation of the linear potential term by the quadratic phase at the cut. -/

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


def tilt (η k : ℝ) : ℂ := ↑(-η/(2*k)) + k*I
def center (s η : ℝ) : ℂ := s+η*I
def osc (L h y η k r : ℝ) := wave L h y (tilt η k) (r*I)
def err (L h y η k r s : ℝ) (q : ℝ → ℝ) :=
  residue L h y q (center s η) (tilt η k) (r*I)
def shift (L h y η k : ℝ) := η/(2*k)+h/(L-y)

theorem norm_beam (x y r : ℝ) (hh : 0 < h) (he : 0 < η) (hk : 0 < k) :
    ‖beam h y (tilt η k) (r*I) x‖^2 = fall y (h*k/η) x := by
  rw [beam,norm_exp,sq,← Real.exp_add,fall]
  congr 1
  simp only [tilt,div_ofReal_re,add_re,mul_re,add_im,mul_im,I_re,I_im,ofReal_re,
    ofReal_im,mul_zero,mul_one,add_zero,zero_add,sub_zero,
    ← ofReal_pow]
  simp only [div_re,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,mul_zero,mul_one,
    zero_add,add_zero,sub_zero]
  norm_num
  field_simp
  ring

theorem osc_norm (L x y r : ℝ) (hh : 0 < h) (he : 0 < η) (hk : 0 < k) :
    ‖osc L h y η k r x‖^2 = taper L y x^2*fall y (h*k/η) x := by
  rw [osc,wave,norm_mul,mul_pow,norm_real,Real.norm_eq_abs,sq_abs,norm_beam _ _ _ hh he hk]

def defect (h η k r s Q t : ℝ) :=
  (Q:ℂ)-center s η-phaseD (tilt η k) (r*I) t^2-h*(r*I)

theorem tilt_formula (η k r t : ℝ) :
    phaseD (tilt η k) (r*I) t = ↑(-η/(2*k)) + ↑(k+r*t)*I := by
  simp only [phaseD,tilt,ofReal_add,ofReal_mul]
  ring

theorem defect_parts {v w : ℝ} (hk : 0 < k) (hs : k^2 = s-v) (hw : 2*k*r = -w)
    (h η Q t : ℝ) :
    (defect h η k r s Q t).re = Q-v-w*t-(η/(2*k))^2+(r*t)^2 ∧
    (defect h η k r s Q t).im = 2*(η/(2*k))*(r*t)-h*r := by
  rw [defect,tilt_formula,center,sq]
  simp only [sub_re,sub_im,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
    I_re,I_im,mul_zero,mul_one,zero_mul,zero_sub,sub_zero,zero_add,add_zero,neg_div]
  constructor
  · linear_combination hs + t*hw
  field_simp
  ring

end BoundaryControl.Proof.Endpoint.Wave
