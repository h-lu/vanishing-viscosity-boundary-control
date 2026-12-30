module

public import Solution.Vertex

/-! The determinant and inverse Blaschke factors share one growth budget at each energy. -/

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


theorem paired (hΩ : 0 < Ω) (he : 0 < E) (hd : 1 < d)
    (hm : (d-1)*(2*Ω) ≤ E) (t : ℝ) :
    ‖((node Ω E:ℂ)+path d t)/((node Ω E:ℂ)-path d t)‖ *
        Prefix.major (energy Ω (path d t)) E ≤
      Real.exp (ratioLog Ω Ω E + 4*(d-1)*Ω/E + Ω/radius Ω E*(radius d t-1)) := by
  let z := path d t
  have hv := he.trans_le (le_radius Ω E)
  have hq : d < node Ω E := sub_pos.mp (pos_of_mul_pos_right
    (he.trans_le (node_gap hΩ he hm)) (by positivity))
  have hn : (node Ω E:ℂ)-z ≠ 0 := sub_ne_zero.mpr (path_ne hq t (zero_lt_one.trans hd))
  rw [add_assoc,Real.exp_add,ratioLog,Real.exp_log (by positivity)]
  rcases max_choice 1 ‖Determinant.atom E (energy Ω z)‖ with hx|hx
  · rw [show Prefix.major _ _ = 1 from hx,mul_one]
    exact bounded_factor hΩ he hd hm t
  have heq : ‖((node Ω E:ℂ)+z)/((node Ω E:ℂ)-z)‖ * ‖Determinant.atom E (energy Ω z)‖ =
      ‖(radius Ω E:ℂ)+height Ω z‖ / E := by
    rw [← norm_mul,Determinant.atom_eq he,div_mul_div_comm,mul_comm ((node Ω E:ℂ)+z),
      factor_pair hΩ he (ne_zero (inside hd t)),mul_comm _ ((node Ω E:ℂ)-z),
      mul_div_mul_left _ _ hn,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  rw [show Prefix.major _ _ = _ from hx,heq,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ he.le
  have hm' : 0 ≤ 4*(d-1)*Ω/E := by have := sub_pos.mpr hd; positivity
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  apply (add_le_add le_rfl (height_norm hΩ hd t)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr
      (le_add_of_nonneg_left hm'))) (by positivity))
  have hh : 1 ≤ radius d t := hd.le.trans (shift_le_radius _ _)
  have hh' : 0 ≤ Ω/radius Ω E*(radius d t-1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hh)
  have h₁ := mul_nonneg hΩ.le hh'
  rw [mul_add,mul_one,add_mul,← mul_assoc (radius Ω E),mul_div_cancel₀ _ hv.ne']
  linarith only [h₁]

end Bend

end BoundaryControl.Proof.Short
