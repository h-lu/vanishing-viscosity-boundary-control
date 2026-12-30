module

public import Solution.ContourReadout

/-! Measurability in both variables for the scaled kernels, including the spatial cutoff. -/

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

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}


theorem regular_model : Regular model :=
  (show Continuous (Function.uncurry model) by
    change Continuous (fun p : ℝ × ℂ => model p.1 p.2)
    unfold model airy damp
    fun_prop).measurable

theorem pivot_meas (S : Finset (Level L a c h)) (d : ℝ) :
    Measurable (pivotTerm S d) := by
  have he : Measurable (fun z : ℂ => blaschke S Level.energy (d*z)) := by
    apply Finset.measurable_prod
    intro i _
    unfold ratio
    fun_prop
  exact (show Continuous (fun z : ℂ => damp (tauReal L a/h) (d*z)) by
    unfold damp; fun_prop).measurable.mul he.inv

theorem field_cont (H : Medium L a c h) :
    Continuous (fun p : ℂ × ℝ => fixedY L a c h p.1 p.2) := by
  simp only [fixedY,dite_eq_left H]
  exact (((Volterra.wave_diff H.hL h H.potential).fst.continuous).comp continuous_fst).eval
    (continuous_projIcc.comp continuous_snd)

namespace Scaling
variable (D : Scaling L a c)


theorem boundary_meas (hh : 0 < h) : Regular (D.boundary h) := by
  let f := fun p : ℝ × ℂ => D.site (a 0*p.1) h
  let s := f ⁻¹' Icc (0:ℝ) L
  have hf : Continuous f := by unfold f site; fun_prop
  have hg : ContinuousOn (fun p => (gauge a h (f p):ℂ)) s :=
    Complex.continuous_ofReal.comp_continuousOn
      ((gauge_smooth D.B.hL D.B.ha h).continuousOn.comp hf.continuousOn (fun _ h => h))
  have ht : Continuous (fun p : ℝ × ℂ => fixedY L a c h (D.vertex h*p.2) (f p)) :=
    (field_cont (D.B.medium hh)).comp ((continuous_const.mul continuous_snd).prodMk hf)
  have hu := (continuousOn_const (c := (a 0:ℂ))).mul (hg.mul ht.continuousOn)
  have hm := hu.measurable_piecewise (continuousOn_const (c := (0:ℂ)))
    (measurableSet_Icc.preimage hf.measurable)
  unfold Regular
  convert hm using 1
  ext1 ⟨X,z⟩
  simp [s,piecewise,boundary,f]

theorem time_regular (p : Stage L a c) : Regular (D.timeKernel p) :=
  ((pivot_meas p.set (D.vertex p.h)).comp measurable_snd).mul
    (show Continuous (fun p : ℝ × ℂ => damp p.1 p.2) by unfold damp; fun_prop).measurable

theorem space_regular (p : Stage L a c) (hp : 0 < p.h) : Regular (D.spaceKernel p) :=
  ((pivot_meas p.set (D.vertex p.h)).comp measurable_snd).mul (D.boundary_meas hp)

end Scaling

end BoundaryControl.Proof.Critical
