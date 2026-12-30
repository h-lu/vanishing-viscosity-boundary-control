module

public import Solution.PoleLift

/-! Lower bound on the inverse product at a positive pole below the spectral gap. -/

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

variable {y : ℝ}

variable {k η θ U : ℝ}


theorem pole_factor (hΩ : 0 < Ω) (hr : 0 < r) (he : r < E) :
    (radius Ω E+Ω)/E * Real.exp (r/E) ≤
      (factor (node Ω E) (node Ω r))⁻¹ := by
  have hE := hr.trans he
  have hq : Real.exp (r/E) ≤ E/(E-r) := by
    rw [le_div_iff₀ (sub_pos.mpr he),mul_comm,← le_div_iff₀ (Real.exp_pos _),div_eq_mul_inv,
      ← Real.exp_neg]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hE.le)
    field_simp
    linarith
  rw [real_factor hΩ hE hr, inv_div]
  calc
    _ ≤ (radius Ω E+Ω)/E * (E/(E-r)) :=
      mul_le_mul_of_nonneg_left hq (div_nonneg (add_nonneg (radius_nonneg _ _) hΩ.le) hE.le)
    _ = (radius Ω E+Ω)/(E-r) := by rw [← mul_div_assoc,div_mul_cancel₀ _ hE.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl (shift_le_radius Ω r))
      (sub_nonneg.mpr he.le)

theorem pole_product (G : Gapped L a c h) (hΩ : 0 < Ω)
    (hr : 0 < r) (hr' : r < Band.gap L a 0) (S : Finset (Level L a c h)) :
    Real.exp ((gross S Ω Ω + r * weight S 0)/h) ≤
      inverse S (node Ω ∘ Level.energy) (node Ω r) := by
  have he : r * weight S 0 / h = ∑ i ∈ S, r / i.energy := by
    rw [weight,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [add_zero]; have := G.hh; field_simp
  rw [add_div,Real.exp_add,gross_exp G S Ω hΩ.le,he,Real.exp_sum,
    ← Finset.prod_mul_distrib,inverse_eq,product,← Finset.prod_inv_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg
    (div_nonneg (add_nonneg (radius_nonneg _ _) hΩ.le) (G.positive i).le) (Real.exp_pos _).le)
      (fun i _ => pole_factor hΩ hr (hr'.trans_le (G.energy i)))

theorem pole_duration (hΩ : 0 < Ω) (ht : 0 < T) (hr : 0 < r)
    (hs : T*r/2 ≤ θ*Ω) :
    (r + radius Ω r)*T/2 ≤ T*Ω/2 + r*(T/2+θ) := by
  have hl : Ω*(radius Ω r-Ω) ≤ r^2 := by
    nlinarith only [radius_sq Ω r,mul_nonneg (radius_nonneg Ω r)
      (sub_nonneg.mpr (shift_le_radius Ω r))]
  apply le_of_mul_le_mul_left _ hΩ
  linarith only [mul_le_mul_of_nonneg_left hl ht.le,mul_le_mul_of_nonneg_right hs hr.le]

end BoundaryControl.Proof.Short
