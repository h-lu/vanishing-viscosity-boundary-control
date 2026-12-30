module

public import Solution.ContactSimple
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Twice integrating the positive square root gives a globally twice differentiable primitive. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}


def oneRoot (x : ℝ) := ∫ t in (0:ℝ)..x, Real.sqrt t
def twoRoot (x : ℝ) := ∫ t in (0:ℝ)..x, oneRoot t

theorem oneRoot_deriv (x : ℝ) : HasDerivAt oneRoot (Real.sqrt x) x :=
  intervalIntegral.integral_hasDerivAt_right (Real.continuous_sqrt.intervalIntegrable 0 x)
    Real.continuous_sqrt.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.continuous_sqrt.continuousAt

theorem oneRoot_cont : Continuous oneRoot :=
  continuous_iff_continuousAt.mpr fun t => (oneRoot_deriv t).continuousAt

theorem twoRoot_deriv (x : ℝ) : HasDerivAt twoRoot (oneRoot x) x :=
  intervalIntegral.integral_hasDerivAt_right (oneRoot_cont.intervalIntegrable 0 x)
    oneRoot_cont.stronglyMeasurable.stronglyMeasurableAtFilter oneRoot_cont.continuousAt

theorem oneRoot_zero (hx : x ≤ 0) : oneRoot x = 0 := by
  unfold oneRoot
  rw [intervalIntegral.integral_symm]
  have h₁ : (∫ t in x..(0:ℝ), Real.sqrt t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    rw [uIoc_of_le hx]
    filter_upwards with t ht using Real.sqrt_eq_zero_of_nonpos ht.2
  simp [h₁]

theorem oneRoot_smooth : ContDiffOn ℝ 2 oneRoot (Iio 0) := by
  exact (contDiffOn_const (c := (0:ℝ))).congr fun _ hx => oneRoot_zero (le_of_lt hx)

theorem oneRoot_positive : ContDiffOn ℝ 2 oneRoot (Ioi 0) := by
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr ?_
  refine ⟨fun t _ => (oneRoot_deriv t).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [show deriv oneRoot = Real.sqrt from funext fun t => (oneRoot_deriv t).deriv]
  exact contDiffOn_id.sqrt fun _ hx => (ne_of_gt hx)

theorem twoRoot_smooth : ContDiff ℝ 2 twoRoot := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t => (twoRoot_deriv t).differentiableAt,by simp,?_⟩
  rw [show deriv twoRoot = oneRoot from funext fun t => (twoRoot_deriv t).deriv]
  refine (contDiff_succ_iff_deriv (n := 0)).mpr
    ⟨fun t => (oneRoot_deriv t).differentiableAt,by simp,?_⟩
  rw [show deriv oneRoot = Real.sqrt from funext fun t => (oneRoot_deriv t).deriv]
  exact contDiff_zero.mpr Real.continuous_sqrt

def primitive (d w k : ℝ) := oneRoot d/w + twoRoot d*k/w^3
def remainder (d w k g : ℝ) := twoRoot d * (3*k^2/w^4-g/w^3)

theorem primitive_deriv {g : ℝ → ℝ} (hq : HasDerivAt q (w x) x)
    (hw : HasDerivAt w (u x) x) (hu : HasDerivAt u (g x) x) (hp : 0 < w x) :
    HasDerivAt (fun t => primitive (q t) (w t) (u t))
      (Real.sqrt (q x) - remainder (q x) (w x) (u x) (g x)) x := by
  have h₁ := ((oneRoot_deriv (q x)).comp x hq).div hw hp.ne'
  have h₂ := (((twoRoot_deriv (q x)).comp x hq).mul hu).div (hw.pow 3) (pow_ne_zero _ hp.ne')
  convert h₁.add h₂ using 1 <;> try rfl
  simp only [Function.comp_apply,Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,remainder]
  field_simp
  ring

end BoundaryControl.Proof.Endpoint
