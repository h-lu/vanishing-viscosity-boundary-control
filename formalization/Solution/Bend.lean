module

public import Solution.PrefixTail

/-! A smooth contour lying on a hyperbola to the right of 1 in the slit coordinate. -/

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


def path (d t : ℝ) : ℂ := ↑(radius d t) + I*t
def tangent (d t : ℝ) : ℂ := ↑(t/radius d t) + I

theorem radius_low (hd : 0 < d) (t : ℝ) : 0 < radius d t :=
  hd.trans_le (shift_le_radius _ _)

theorem abs_le_radius (d t : ℝ) : |t| ≤ radius d t := by
  apply le_of_sq_le_sq _ (radius_nonneg _ _)
  rw [sq_abs,radius_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem radius_cont (d : ℝ) : Continuous (radius d) := by unfold radius; fun_prop

theorem path_cont (d : ℝ) : Continuous (path d) := by
  exact (continuous_ofReal.comp (radius_cont d)).add
    (continuous_const.mul continuous_ofReal)

theorem tangent_cont (hd : 0 < d) : Continuous (tangent d) :=
  (continuous_ofReal.comp (continuous_id.div (radius_cont d)
    (fun t => (radius_low hd t).ne'))).add continuous_const

theorem tangent_norm (hd : 0 < d) (t : ℝ) : ‖tangent d t‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [norm_I,norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (radius_low hd t)]
  linarith [div_le_one_of_le₀ (abs_le_radius d t) (radius_low hd t).le]

theorem derivative (hd : 0 < d) (t : ℝ) : HasDerivAt (path d) (tangent d t) t := by
  have hr : HasDerivAt (radius d) (t/radius d t) t := by
    have ht := ((((hasDerivAt_id' t).pow 2).add_const (d^2)).sqrt
      (by positivity : t^2+d^2 ≠ 0))
    convert ht using 1
    · rfl
    norm_num [radius]
    ring
  simpa only [ofReal_one,mul_one] using! hr.ofReal_comp.add
    ((hasDerivAt_id' t).ofReal_comp.const_mul I)

@[simp] theorem path_re (d t : ℝ) : (path d t).re = radius d t := by simp [path]
@[simp] theorem path_im (d t : ℝ) : (path d t).im = t := by simp [path]

theorem path_ne (he : d < E) (t : ℝ) (hd : 0 < d) : (E:ℂ) ≠ path d t := by
  intro h
  have ht : t = 0 := by simpa using congrArg im h.symm
  subst t
  have h' := congrArg re h
  simp [radius,Real.sqrt_sq hd.le,he.ne'] at h'

theorem path_slit (hd : 0 < d) (he : d < E) (t : ℝ) : (E:ℂ)-path d t ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases eq_or_ne t 0 with rfl|ht
  · left; simp [radius,Real.sqrt_sq hd.le,he]
  right; simp [ht]

def wallPath (d R : ℝ) := Contour.path (radius d R) I

@[simp] theorem wall_re (d R t : ℝ) : (wallPath d R t).re = radius d R := by
  simp [wallPath,Contour.path]
@[simp] theorem wall_im (d R t : ℝ) : (wallPath d R t).im = t := by simp [wallPath,Contour.path]

theorem wall_end (d R : ℝ) :
    wallPath d R R = path d R ∧ wallPath d R (-R) = path d (-R) := by
  simp [wallPath,Contour.path,path,radius]

def along (d R : ℝ) (f : ℂ → ℂ) :=
  ∫ t in -R..R, tangent d t * f (path d t)
def close (d R : ℝ) (f : ℂ → ℂ) :=
  ∫ t in -R..R, I * f (wallPath d R t)

end Bend

end BoundaryControl.Proof.Short
