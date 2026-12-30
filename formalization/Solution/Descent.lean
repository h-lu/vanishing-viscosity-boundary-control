module

public import Solution.EvenFactor
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! Removing the square-root branch by evenness, including both tips of the slit. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


theorem sqrt_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt,← Complex.cpow_mul_nat]
  norm_num

theorem sqrt_re (z : ℂ) : z.sqrt.re = Real.sqrt ((‖z‖+z.re)/2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp

theorem even_root {f : ℂ → ℂ} (he : ∀ z, f (-z) = f z) {q : ℂ} (hz : q^2 = z) :
    f z.sqrt = f q := by
  have h := (sqrt_sq z).trans hz.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · rw [h]
  rw [h,he]

theorem even_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z) :
    Differentiable ℂ (fun z : ℂ => f z.sqrt) := by
  have hd (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (fun y : ℂ => f y.sqrt) z := by
    by_cases ha : z ∈ Complex.slitPlane
    · exact (hf _).comp z (Complex.differentiableAt_sqrt ha)
    have hb : -z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at ha ⊢
      push Not at ha
      have hn : z.re ≠ 0 := fun h => hz (Complex.ext h ha.2)
      exact .inl (by rw [Complex.neg_re]; exact neg_pos.mpr (lt_of_le_of_ne ha.1 hn))
    have hx : (fun y : ℂ => f y.sqrt) = fun y : ℂ => f (Complex.I*(-y).sqrt) := by
      ext y : 1
      apply even_root he
      rw [mul_pow,sqrt_sq,Complex.I_sq,neg_mul,one_mul,neg_neg]
    rw [hx]
    exact (hf _).comp z (((Complex.differentiableAt_sqrt hb).comp z
      (differentiableAt_id.neg)).const_mul _)
  intro z
  by_cases hz : z = 0
  · subst z
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z h using hd z h
    · exact (hf.continuous.continuousAt.comp (Complex.continuousAt_sqrt (.inl le_rfl)))
  exact hd z hz

def radial (Ω : ℝ) (z : ℂ) := Complex.sqrt (z^2+(Ω:ℂ)^2)

namespace Multiplier
variable (A : Multiplier S w b h T)

def transfer (Ω : ℝ) (z : ℂ) := A.m (radial Ω z)

theorem transfer_entire (Ω : ℝ) : Differentiable ℂ (A.transfer Ω) :=
  (even_entire A.entire A.even).comp (show Differentiable ℂ (fun z : ℂ => z^2+(Ω:ℂ)^2) by fun_prop)

theorem value {q : ℂ} (hq : q^2 = z^2+(Ω:ℂ)^2) :
    A.transfer Ω z = A.m q := even_root A.even hq

end Multiplier

end BoundaryControl.Proof.Short
