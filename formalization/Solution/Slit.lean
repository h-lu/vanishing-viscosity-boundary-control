module

public import Solution.Interpolate

/-! A rational coordinate on the slit plane that turns each two-energy factor into an ordinary half-plane reflection. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


def node (Ω E : ℝ) := (E+radius Ω E)/Ω

def energy (Ω : ℝ) (z : ℂ) := (Ω:ℂ)/2 * (z-z⁻¹)
def height (Ω : ℝ) (z : ℂ) := (Ω:ℂ)/2 * (z+z⁻¹)

theorem node_gt (hΩ : 0 < Ω) (he : 0 < E) : 1 < node Ω E := by
  rw [node,one_lt_div hΩ]
  linarith [shift_le_radius Ω E]

theorem node_pos (hΩ : 0 < Ω) (he : 0 < E) : 0 < node Ω E :=
  zero_lt_one.trans (node_gt hΩ he)

theorem node_inv (hΩ : 0 < Ω) (he : 0 < E) : (node Ω E)⁻¹ = (radius Ω E-E)/Ω := by
  have hr := hΩ.trans (shift_lt_radius he Ω)
  rw [node,inv_div,div_eq_div_iff (by positivity) hΩ.ne']
  linarith [radius_sq Ω E]

theorem energy_node (hΩ : 0 < Ω) (he : 0 < E) : energy Ω (node Ω E) = E := by
  rw [energy,← Complex.ofReal_inv,node_inv hΩ he,node]
  have hn := Complex.ofReal_ne_zero.mpr hΩ.ne'
  push_cast
  field_simp
  ring

theorem height_node (hΩ : 0 < Ω) (he : 0 < E) : height Ω (node Ω E) = radius Ω E := by
  rw [height,← Complex.ofReal_inv,node_inv hΩ he,node]
  have hn := Complex.ofReal_ne_zero.mpr hΩ.ne'
  push_cast
  field_simp
  ring

theorem node_injective (hΩ : 0 < Ω) (hw : ∀ i, 0 < w i) (hi : Function.Injective w) :
    Function.Injective (node Ω ∘ w) := by
  intro i j h
  apply hi
  apply Complex.ofReal_injective
  rw [← energy_node hΩ (hw i),← energy_node hΩ (hw j)]
  rw [show node Ω (w i) = node Ω (w j) from h]

theorem radius_injective (Ω : ℝ) (hw : ∀ i, 0 < w i) (hi : Function.Injective w) :
    Function.Injective (radius Ω ∘ w) := by
  intro i j h
  apply hi
  exact le_antisymm (le_of_not_gt fun e => (radius_lt (hw j) e Ω).ne' h)
    (le_of_not_gt fun e => (radius_lt (hw i) e Ω).ne h)

theorem height_sq (Ω : ℝ) (hz : z ≠ 0) : height Ω z ^ 2 = energy Ω z ^ 2 + (Ω:ℂ)^2 := by
  unfold energy height
  field_simp
  ring

theorem height_add (Ω : ℝ) (z : ℂ) : energy Ω z + height Ω z = (Ω:ℂ)*z := by
  unfold energy height
  ring

theorem factor_pair (hΩ : 0 < Ω) (he : 0 < E) (hz : z ≠ 0) :
    ((E:ℂ)-energy Ω z) * ((node Ω E:ℂ)+z) =
      ((radius Ω E:ℂ)+height Ω z)*((node Ω E:ℂ)-z) := by
  rw [← energy_node hΩ he,← height_node hΩ he]
  have hn := Complex.ofReal_ne_zero.mpr (node_pos hΩ he).ne'
  unfold energy height
  field_simp
  ring

theorem real_factor (hΩ : 0 < Ω) (he : 0 < E) (hu : 0 < u) :
    factor (node Ω E) (node Ω u) = (E-u)/(radius Ω E+radius Ω u) := by
  have h₁ := node_pos hΩ he
  have h₂ := node_pos hΩ hu
  have h₃ := hΩ.trans (shift_lt_radius he Ω)
  have h₄ := hΩ.trans (shift_lt_radius hu Ω)
  rw [factor,div_eq_div_iff (by positivity) (by positivity)]
  have hx := factor_pair hΩ he (Complex.ofReal_ne_zero.mpr h₂.ne')
  rw [energy_node hΩ hu,height_node hΩ hu] at hx
  have hy : (E-u)*(node Ω E+node Ω u) =
      (radius Ω E+radius Ω u)*(node Ω E-node Ω u) := by exact_mod_cast hx
  linarith

end BoundaryControl.Proof.Short
