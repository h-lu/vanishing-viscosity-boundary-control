module

public import Solution.CubicProduct

/-! The rescaled reflection multiplier has a universal cubic limit at the exact critical time. -/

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


def airy (z : ℂ) := Complex.exp (z^3/4)

namespace Scaling
variable (D : Scaling L a c)


theorem vertex_small (z : ℂ) :
    ∀ᶠ p in D.regime, D.vertex p.h*‖z‖ ≤ Band.gap L a 0/2 :=
  ((D.vz.comp D.visc).mul_const ‖z‖).eventually_le_const
    (by simpa using half_pos D.B.gap_pos)

theorem errors_zero (z : ℂ) :
    Tendsto (fun p => errors p.set (D.vertex p.h) z) D.regime (𝓝 0) := by
  have ht := (((D.vz.comp D.visc).mul_const (‖z‖^4)).div_const (D.A*Band.gap L a 0)).mul D.cube
  rw [zero_mul,zero_div,zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [D.gap,D.vertex_small z] with p hp hs
  have G := hp.some
  exact errors_bound G (D.vp G.hh) D.pos (D.vh G.hh) hs p.set

theorem pivot_limit (z : ℂ) :
    Tendsto (fun p => pivotTerm p.set (D.vertex p.h) z) D.regime (𝓝 (airy z)) := by
  have ht := (((D.linear.ofReal.mul_const z).add (D.cube.ofReal.const_mul
    ((↑(2/(3*D.A)):ℂ)*z^3))).add (D.errors_zero z)).cexp
  have he : (↑(0:ℝ):ℂ)*z+(↑(2/(3*D.A)):ℂ)*z^3*↑(3*D.A/8)+0 = z^3/4 := by
    have := Complex.ofReal_ne_zero.mpr D.pos.ne'
    push_cast
    field_simp
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [D.gap,D.vertex_small z] with p hp hs
  have G := hp.some
  exact (pivot_formula G (D.vp G.hh) D.pos (D.vh G.hh) hs p.set).symm

end Scaling

end BoundaryControl.Proof.Critical
