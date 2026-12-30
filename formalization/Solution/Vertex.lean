module

public import Solution.SlitRegion

/-! A uniform estimate for moving the contour vertex, measured in the inverse-energy trace. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}

namespace Bend


variable {q : ℝ}

theorem node_ratio (hΩ : 0 < Ω) (he : 0 < E) :
    (node Ω E + 1)/(node Ω E - 1) = (radius Ω E + Ω)/E := by
  have hq := sub_pos.mpr (node_gt hΩ he)
  rw [div_eq_div_iff hq.ne' he.ne',node]
  field_simp
  linarith [radius_sq Ω E]

theorem node_speed (hΩ : 0 < Ω) (he : 0 < E) :
    2*node Ω E / ((node Ω E)^2+1) = Ω / radius Ω E := by
  have hv := he.trans_le (le_radius Ω E)
  rw [div_eq_div_iff (by positivity) hv.ne',node]
  field_simp
  linarith [radius_sq Ω E]

theorem node_gap (hΩ : 0 < Ω) (_he : 0 < E) (hd : (d-1)*(2*Ω) ≤ E) :
    E ≤ 2*Ω*(node Ω E-d) := by
  rw [node,mul_sub,mul_assoc, mul_div_cancel₀ _ hΩ.ne']
  linarith [shift_le_radius Ω E]

theorem vertex (hΩ : 0 < Ω) (he : 0 < E) (hd : 1 < d) (hm : (d-1)*(2*Ω) ≤ E) :
    (node Ω E+d)/(node Ω E-d) ≤
      (radius Ω E+Ω)/E * Real.exp (4*(d-1)*Ω/E) := by
  have hg := node_gap hΩ he hm
  have hq := sub_pos.mpr (node_gt hΩ he)
  have hx : 0 < node Ω E-d := pos_of_mul_pos_right (he.trans_le hg) (by positivity)
  rw [← node_ratio hΩ he]
  have hp := node_pos hΩ he
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (mul_nonneg hp.le (sub_nonneg.mpr hd.le)))
  have h₂ := mul_pos (mul_pos (sub_pos.mpr hd) hΩ) hx
  field_simp
  linarith only [h₁,h₂]

theorem bounded_factor (hΩ : 0 < Ω) (he : 0 < E) (hd : 1 < d) (hm : (d-1)*(2*Ω) ≤ E)
    (t : ℝ) :
    ‖((node Ω E:ℂ)+path d t)/((node Ω E:ℂ)-path d t)‖ ≤
      (radius Ω E+Ω)/E *
        Real.exp (4*(d-1)*Ω/E + Ω/radius Ω E*(radius d t-1)) := by
  have hv := he.trans_le (le_radius Ω E)
  have hq : d < node Ω E := sub_pos.mp (pos_of_mul_pos_right
    (he.trans_le (node_gap hΩ he hm)) (by positivity))
  apply (quotient_factor hd.le hq t).trans
  rw [node_speed hΩ he,Real.exp_add,← mul_assoc]
  apply mul_le_mul (vertex hΩ he hd hm) _ (Real.exp_pos _).le (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Bend

end BoundaryControl.Proof.Short
