module

public import Solution.EdgeSlope

/-! Charging a separated pole to the true finite-horizon control cost. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}

namespace Endpoint

variable {ρ α b : ℝ}


theorem obstruction {A F C g W M : ℝ}
    (hh : 0 < h) (hW : 0 < W) (hw : h*W ≤ M)
    (hf : F ≤ A-g) (hc : C ≤ A-g)
    (hx : (Real.sqrt L + 1)*M*Real.exp (-g/h) < h)
    (hr : |x-Real.exp (A/h)/W| ≤ Real.exp (F/h))
    (hu : |x| ≤ Real.exp (C/h)*Real.sqrt L) : False := by
  have h₀ := Real.exp_pos (A/h)
  have h₁ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hf hh.le)
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hc hh.le)) (Real.sqrt_nonneg L)
  have h₃ : Real.exp (A/h)/W ≤ (Real.sqrt L + 1)*Real.exp ((A-g)/h) := by
    linarith only [neg_le_abs (x-Real.exp (A/h)/W),le_abs_self x,hr,hu,h₁,h₂]
  rw [sub_eq_add_neg,add_div,Real.exp_add,div_le_iff₀ hW] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (Real.sqrt L+1)*Real.exp (-g/h) * Real.exp (A/h) by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₃ hh.le,h₄,mul_lt_mul_of_pos_left hx h₀]

theorem charge (G : Gapped L a c h) (hr : 0 < r) (U : Lift L a c h r)
    (ht : 0 ≤ T) (hT : T ≤ t) (hh : h ≤ 1) (hi : i ∉ S) (h₁ : h ≤ i.energy)
    (h₂ : i.energy ≤ m L a+1) (h₃ : h ≤ D-i.energy)
    (he : ∀ j ∈ S, D+(D-i.energy) < j.energy)
    (hf : logProduct S D-D*t ≤ logProduct S i.energy-i.energy*t-b)
    (hc : rate L a T-ε ≤ logProduct S i.energy-i.energy*t-b)
    (hx : (Real.sqrt L+1)*(m L a+1+r)*Real.exp (-b/h) < h) :
    ENNReal.ofReal (Real.exp ((rate L a T-ε)/h)) ≤ cost L a c h T := by
  by_contra! hcost
  have hh' := G.hh
  have hi' := G.positive i
  have hW : 0 < i.rate + r := add_pos (div_pos hi' hh') hr
  have hw : h * (i.rate+r) ≤ m L a+1+r := by
    change h * (i.energy / h + r) ≤ _
    rw [mul_add,mul_div_cancel₀ _ hh'.ne']
    exact add_le_add h₂ (mul_le_of_le_one_left hr.le hh)
  exact obstruction G.hh hW hw hf hc hx
    (response_crossed G hi (by linarith) (ht.trans hT) hr he h₃)
    (response_bound G ht hT hr U (Real.exp_pos _).le hcost.le S i h₁)

end Endpoint


end BoundaryControl.Proof.Spectrum.Forward
