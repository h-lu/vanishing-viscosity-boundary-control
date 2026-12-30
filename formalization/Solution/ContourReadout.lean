module

public import Solution.SpatialEnvelope
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Contour measurements of general real half-line inputs. The factor from the two rays is kept explicit. -/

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


def Direction (u : ℂ) : Prop := u = 1+I ∨ u = 1-I
theorem up : Direction (1+I) := .inl rfl
theorem down : Direction (1-I) := .inr rfl

def route (u : ℂ) (v : ℝ) := path 1 u v

theorem Direction.ray (hu : Direction u) (hv : 0 ≤ v) : Ray 1 v (route u v) := by
  rcases hu with rfl|rfl
  · simpa [route] using upper zero_lt_one hv
  · simpa [route] using Contour.lower zero_lt_one hv

theorem Direction.norm (hu : Direction u) : ‖u‖ = Real.sqrt 2 := by
  rcases hu with rfl|rfl <;> norm_num [Complex.norm_def,normSq_apply]

theorem residue_norm : ‖Contour.residue‖ = 2*Real.pi := by
  rw [Contour.residue,norm_mul,norm_I,mul_one,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num

def beam (F : ℝ → ℂ → ℂ) (g : HalfLine.Space) (X : ℝ) (u : ℂ) (v : ℝ) :=
  u * (F X (route u v) * lap g (route u v))

def leg (F : ℝ → ℂ → ℂ) (g : HalfLine.Space) (X : ℝ) (u : ℂ) :=
  ∫ v, beam F g X u v ∂HalfLine.measure

def readout (F : ℝ → ℂ → ℂ) (g : HalfLine.Space) (X : ℝ) :=
  (leg F g X (1+I) - leg F g X (1-I)) / Contour.residue

def power (F : ℝ → ℂ → ℂ) (g : HalfLine.Space) :=
  ∫ X, ‖readout F g X‖^2 ∂HalfLine.measure

def Regular (F : ℝ → ℂ → ℂ) := Measurable (Function.uncurry F)

instance : SigmaFinite HalfLine.measure := by unfold HalfLine.measure; infer_instance

theorem pos_ae : ∀ᵐ t ∂HalfLine.measure, 0 < t := ae_restrict_mem measurableSet_Ioi

theorem lap_meas (g : HalfLine.Space) : Measurable (lap g) := by
  have hq : Measurable (fun p : ℂ × ℝ => (↑(g p.2):ℂ) * exp (-p.1*p.2)) :=
    (Complex.measurable_ofReal.comp ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).mul
      (show Continuous (fun p : ℂ × ℝ => exp (-p.1*p.2)) by fun_prop).measurable
  exact (hq.stronglyMeasurable.integral_prod_right' (ν := HalfLine.measure)).measurable

theorem route_cont (u : ℂ) : Continuous (route u) := path_cont _ _

theorem Regular.beam_meas (hF : Regular F) (g : HalfLine.Space) (u : ℂ) :
    Measurable (fun p : ℝ × ℝ => beam F g p.1 u p.2) := by
  have ht : Measurable (fun p : ℝ × ℝ => route u p.2) := (route_cont u).measurable.comp measurable_snd
  unfold Regular at hF
  exact measurable_const.mul ((hF.comp (measurable_fst.prodMk ht)).mul ((lap_meas g).comp ht))

theorem Regular.leg_meas (hF : Regular F) (g : HalfLine.Space) (u : ℂ) :
    Measurable (fun X => leg F g X u) :=
  ((hF.beam_meas g u).stronglyMeasurable.integral_prod_right' (ν := HalfLine.measure)).measurable

theorem Regular.output_meas (hF : Regular F) (g : HalfLine.Space) : Measurable (readout F g) :=
  ((hF.leg_meas g _).sub (hF.leg_meas g _)).div_const _

theorem Regular.along (hF : Regular F) (X : ℝ) (u : ℂ) :
    Measurable (fun v => F X (route u v)) :=
  (show Measurable (Function.uncurry F) from hF).comp
    ((measurable_const (a := X)).prodMk (route_cont u).measurable)

theorem beam_bound (F : ℝ → ℂ → ℂ) (g : HalfLine.Space) (X : ℝ) (hu : Direction u) (hv : 0 ≤ v) :
    ‖beam F g X u v‖ ≤ ‖F X (route u v)‖ * ‖g‖ := by
  have h := hu.ray hv
  have hp : Real.sqrt 2 ≤ Real.sqrt (2*(route u v).re) :=
    Real.sqrt_le_sqrt (by rw [h.re]; linarith)
  rw [beam,norm_mul,norm_mul,hu.norm,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← le_div_iff₀' (by positivity : 0 < Real.sqrt 2)]
  exact (lap_bound g h.re_pos).trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hp)

end BoundaryControl.Proof.Critical
