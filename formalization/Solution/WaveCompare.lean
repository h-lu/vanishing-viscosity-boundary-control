module

public import Solution.SmallResidual

/-! Difference of the local spectral weight and the normalized Parseval mass of the wave. -/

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


def poisson (η t : ℝ) := η/(t^2+η^2)

theorem poisson_pos (he : 0 < η) (t : ℝ) : 0 < poisson η t := by unfold poisson; positivity

def intensity (y ρ k : ℝ) (i : Level L a c h) :=
  (h*D L i.φ y + ρ*i.φ y)^2 + k^2*i.φ y^2

def contribution (y ρ k s η : ℝ) (i : Level L a c h) :=
  h*poisson η (i.energy-s)*intensity y ρ k i

theorem intensity_nonneg (y ρ k : ℝ) (i : Level L a c h) :
    0 ≤ intensity y ρ k i := by unfold intensity; positivity

theorem jump_norm (y η k r : ℝ) (i : Level L a c h) :
    ‖jump i y (momentum L h y (tilt η k) (r*I) y)‖^2 =
      intensity y (shift L h y η k) k i := by
  rw [jump,momentum_cut,norm_pair,tilt,intensity,shift,
    ← ofReal_div,sub_re,sub_im,mul_re,mul_im]
  simp only [sub_re,sub_im,add_re,add_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  ring

theorem norm_compare {x y : ℂ} (hd : 0 < d) (hs : d ≤ 1) :
    |‖x-y‖^2-‖x‖^2| ≤ d*‖x‖^2+(2/d)*‖y‖^2 := by
  have h₁ := abs_norm_sub_norm_le (x-y) x
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h₁
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul (add_le_add (norm_sub_le _ _) le_rfl) h₁ (abs_nonneg _)
    (by positivity)).trans
  field_simp
  linarith only [sq_nonneg (d*‖x‖-‖y‖),mul_le_mul_of_nonneg_right hs (sq_nonneg ‖y‖)]

theorem compare {x y z : ℂ} (hh : 0 < h) (he : 0 < η) (hd : 0 < d) (hs : d ≤ 1)
    (hw : ((E:ℂ)-center s η)*x-y = h*z) :
    |h*poisson η (E-s)*‖z‖^2-η/h*‖x‖^2| ≤
      d*(η/h)*‖x‖^2+(2/d)/(h*η)*‖y‖^2 := by
  have hk : ‖(E:ℂ)-center s η‖^2 = (E-s)^2+η^2 := by
    rw [norm_pair,center]
    simp
  have hn := norm_compare (x := ((E:ℂ)-center s η)*x) (y := y) hd hs
  rw [hw,norm_mul,norm_real,Real.norm_eq_abs,mul_pow,sq_abs,norm_mul,mul_pow,hk] at hn
  have hp := poisson_pos he (E-s)
  have heq : h*poisson η (E-s)*‖z‖^2-η/h*‖x‖^2 =
      poisson η (E-s)/h * (h^2*‖z‖^2-((E-s)^2+η^2)*‖x‖^2) := by
    unfold poisson
    field_simp
  rw [heq,abs_mul,abs_of_pos (div_pos hp hh)]
  refine (mul_le_mul_of_nonneg_left hn (div_pos hp hh).le).trans ?_
  have hc : poisson η (E-s) ≤ 1/η := by
    rw [poisson,div_le_div_iff₀ (by positivity) he]
    linarith [sq_nonneg (E-s)]
  rw [mul_add]
  apply add_le_add
  · unfold poisson
    field_simp
    exact le_rfl
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ he).mp hc) (sq_nonneg ‖y‖)]

end BoundaryControl.Proof.Endpoint.Wave
