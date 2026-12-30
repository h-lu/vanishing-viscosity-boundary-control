module

public import Solution.FrozenLimit

/-! Returning to the original spatial gauge and extending the scaled observation by zero. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

variable {q : ℝ} {k : ℂ}


namespace Scaling
variable (D : Scaling L a c)


theorem gauge_error (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun h => (-F a (D.site r h) + a 0/2*D.site r h)/h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hc⟩ := primitive_error D.B.hL D.B.ha
  have ht := (D.site_sq r).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [D.site_mem hr,self_mem_nhdsWithin] with h hx (hh : 0 < h)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hh,neg_add_eq_sub,abs_sub_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc _ hx) hh.le

def boundary (h X : ℝ) (z : ℂ) : ℂ :=
  let x := D.site (a 0*X) h
  if x ∈ Icc 0 L then (a 0:ℂ) * (gauge a h x * fixedY L a c h (D.vertex h*z) x) else 0

theorem boundary_limit (hp : Positive L a) (hX : 0 < X) (hz : 0 < z.re) :
    Tendsto (fun h => D.boundary h X z) (𝓝[>] (0:ℝ)) (𝓝 (damp X z)) := by
  have h₀ := hp _ (left_mem_Icc.mpr D.B.hL.le)
  have he : V a 0 = (a 0/2)^2 := by rw [V,p,abs_of_pos h₀]
  have hu := D.frozen_limit (half_pos h₀) he hX hz
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show (2:ℂ)*↑(a 0/2) = ↑(a 0) by push_cast; ring] at hu
  have hr := (mul_pos h₀ hX).le
  have ht := (((D.gauge_error _ hr).rexp.ofReal).mul hu).const_mul (a 0:ℂ)
  rw [Real.exp_zero,Complex.ofReal_one,one_mul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h₀.ne')] at ht
  apply ht.congr'
  filter_upwards [D.site_mem hr] with h hh
  simp only [boundary,ite_eq_left hh,← mul_assoc]
  rw [mul_assoc (↑(a 0):ℂ),← Complex.ofReal_mul,freeze,gauge,← Real.exp_add]
  congr 4
  ring

def timeKernel (p : Stage L a c) (X : ℝ) (z : ℂ) :=
  pivotTerm p.set (D.vertex p.h) z * damp X z

def spaceKernel (p : Stage L a c) (X : ℝ) (z : ℂ) :=
  pivotTerm p.set (D.vertex p.h) z * D.boundary p.h X z

theorem time_limit (X : ℝ) (z : ℂ) :
    Tendsto (fun p => D.timeKernel p X z) D.regime (𝓝 (airy z*damp X z)) :=
  (D.pivot_limit z).mul_const _

theorem space_limit (hp : Positive L a) (hX : 0 < X) (hz : 0 < z.re) :
    Tendsto (fun p => D.spaceKernel p X z) D.regime (𝓝 (airy z*damp X z)) :=
  (D.pivot_limit z).mul ((D.boundary_limit hp hX hz).comp D.visc)

end Scaling

end BoundaryControl.Proof.Critical
