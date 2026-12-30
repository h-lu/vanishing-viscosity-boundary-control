module

public import Solution.Preparation

/-! The shifted frequencies and the geometry of the square root on and off the imaginary axis. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


def radius (Ω E : ℝ) := Real.sqrt (E^2+Ω^2)

theorem radius_sq (Ω E : ℝ) : (radius Ω E)^2 = E^2+Ω^2 := Real.sq_sqrt (by positivity)

theorem radius_nonneg (Ω E : ℝ) : 0 ≤ radius Ω E := Real.sqrt_nonneg _

theorem le_radius (Ω E : ℝ) : E ≤ radius Ω E :=
  le_of_sq_le_sq (by rw [radius_sq]; linarith [sq_nonneg Ω]) (radius_nonneg _ _)

theorem shift_le_radius (Ω E : ℝ) : Ω ≤ radius Ω E :=
  le_of_sq_le_sq (by rw [radius_sq]; linarith [sq_nonneg E]) (radius_nonneg _ _)

theorem shift_lt_radius (he : 0 < E) (Ω : ℝ) : Ω < radius Ω E :=
  lt_of_pow_lt_pow_left₀ 2 (radius_nonneg _ _) (by rw [radius_sq]; linarith [sq_pos_of_pos he])

theorem radius_lt (he : 0 < E) (hu : E < u) (Ω : ℝ) : radius Ω E < radius Ω u :=
  lt_of_pow_lt_pow_left₀ 2 (radius_nonneg _ _) (by rw [radius_sq,radius_sq]; nlinarith)

theorem radial_sq (Ω : ℝ) (z : ℂ) : (radial Ω z)^2 = z^2+(Ω:ℂ)^2 := sqrt_sq _

theorem radial_re (Ω : ℝ) (z : ℂ) : 0 ≤ (radial Ω z).re := by
  rw [radial,sqrt_re]
  exact Real.sqrt_nonneg _

theorem radial_bound (hΩ : 0 < Ω) (z : ℂ) : (radial Ω z).re ≤ |z.re|+Ω := by
  have hn := norm_add_le (z^2) ((Ω:ℂ)^2)
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΩ,Complex.sq_norm,
    Complex.normSq_apply] at hn
  rw [radial,sqrt_re,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  simp only [Complex.add_re,sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  simp only [sq] at hn
  linarith [mul_nonneg (abs_nonneg z.re) hΩ.le,sq_abs z.re]

theorem radial_norm (hΩ : 0 < Ω) (z : ℂ) : ‖z‖ ≤ ‖radial Ω z‖+Ω := by
  have ht := norm_sub_le ((radial Ω z)^2) ((Ω:ℂ)^2)
  rw [norm_pow,norm_pow,radial_sq,add_sub_cancel_right,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hΩ] at ht
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [norm_nonneg (radial Ω z)]

theorem plus_norm {q : ℂ} (he : 0 ≤ E) (hq : 0 ≤ q.re) :
    E ≤ ‖(E:ℂ)+q‖ ∧ ‖q‖ ≤ ‖(E:ℂ)+q‖ := by
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_add] <;> nlinarith [sq_nonneg q.im]

theorem radial_factor (hΩ : 0 < Ω) (he : 0 < E) (z : ℂ) :
    ‖(E:ℂ)-z‖ ≤ 3*‖(radius Ω E:ℂ)+radial Ω z‖ := by
  obtain ⟨h₁,h₂⟩ := plus_norm (radius_nonneg Ω E) (radial_re Ω z)
  have hn := norm_sub_le (E:ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hn
  linarith [radial_norm hΩ z,le_radius Ω E,shift_le_radius Ω E]

theorem radial_axis (hΩ : 0 < Ω) (hz : z.re = 0) :
    (radial Ω z).re ≤ Ω ∧ ((radial Ω z).re = 0 ∨ (radial Ω z).im = 0) := by
  have hx := congrArg Complex.im (radial_sq Ω z)
  simp only [sq,Complex.add_im,Complex.mul_im,Complex.ofReal_im,hz,mul_zero,zero_mul,
    add_zero] at hx
  refine ⟨by simpa [hz] using radial_bound hΩ z,mul_eq_zero.mp (by linarith)⟩

theorem radial_axis_norm (Ω E : ℝ) (hz : z.re = 0) :
    ‖(E:ℂ)-z‖^2 =
      ‖(radius Ω E:ℂ)-radial Ω z‖ * ‖(radius Ω E:ℂ)+radial Ω z‖ := by
  rw [← norm_mul,mul_comm ((radius Ω E:ℂ)-_),← sq_sub_sq,radial_sq,← Complex.ofReal_pow,
    radius_sq,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,add_sub_add_right_eq_sub,
    sq_sub_sq, norm_mul]
  have he : ‖(E:ℂ)+z‖ = ‖(E:ℂ)-z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm,Complex.normSq_apply,hz]
  rw [he,sq]

end BoundaryControl.Proof.Short
