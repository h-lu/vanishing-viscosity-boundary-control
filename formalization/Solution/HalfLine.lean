module

public import Solution.Extension
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Real L² on positive time. The exponential Gram kernel and the two pieces of a moment constraint. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine

def measure : Measure ℝ := volume.restrict (Ioi (0:ℝ))
abbrev Space := Lp ℝ 2 measure

variable {T r s t : ℝ}

theorem exp_mem (hs : 0 < s) : MemLp (fun t => Real.exp (-s*t)) 2 measure := by
  apply (memLp_two_iff_integrable_sq (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable).mpr
  have h := integrableOn_exp_mul_Ioi (show -s + -s < 0 by linarith) 0
  simpa only [add_mul,Real.exp_add,sq,measure,IntegrableOn] using! h

def kernel (s : ℝ) : Space := if hs : 0 < s then (exp_mem hs).toLp _ else 0

theorem kernel_ae (hs : 0 < s) : kernel s =ᵐ[measure] fun t => Real.exp (-s*t) := by
  rw [kernel,dite_eq_left hs]
  exact (exp_mem hs).coeFn_toLp

theorem pairing_ae {f g : Space} {u v : ℝ → ℝ}
    (hf : f =ᵐ[measure] u) (hg : g =ᵐ[measure] v) :
    inner ℝ f g = ∫ x, u x * v x ∂measure := by
  rw [pairing _ _ hg]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]

theorem gram (hs : 0 < s) (ht : 0 < t) : inner ℝ (kernel s) (kernel t) = 1/(s+t) := by
  rw [pairing_ae (kernel_ae hs) (kernel_ae ht),measure]
  simp_rw [← Real.exp_add,← add_mul]
  rw [integral_exp_mul_Ioi (by linarith : -s + -t < 0),mul_zero,Real.exp_zero,← neg_add,neg_div_neg_eq]

theorem kernel_norm_sq (hs : 0 < s) : ‖kernel s‖^2 = 1/(2*s) := by
  rw [← real_inner_self_eq_norm_sq,gram hs hs,two_mul]

theorem key_restrict : measure.restrict (Ioo 0 T) = dx T :=
  Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self

theorem short_mem (f : Data T) :
    MemLp ((Ioo 0 T).indicator (fun t => f (T-t))) 2 measure := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,key_restrict]
  exact (Lp.memLp f).comp_measurePreserving (reversal T)

def short (f : Data T) : Space := (short_mem f).toLp _

theorem short_ae (f : Data T) :
    short f =ᵐ[measure] (Ioo 0 T).indicator (fun t => f (T-t)) := (short_mem f).coeFn_toLp

theorem short_norm (f : Data T) : ‖short f‖ = ‖f‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [norm_square _ (short_ae f),norm_square f (EventuallyEq.refl _ _)]
  calc
    _ = ∫ t, (Ioo 0 T).indicator (fun t => f (T-t)^2) t ∂measure := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
    _ = _ := by rw [integral_indicator measurableSet_Ioo,key_restrict,
      reverse_integral T (fun t => f t ^ 2)]

theorem short_inner (f : Data T) {v : Space} {g : ℝ → ℝ} (hv : v =ᵐ[measure] g) :
    inner ℝ (short f) v = ∫ t, f (T-t) * g t ∂dx T := by
  rw [pairing_ae (short_ae f) hv]
  simp_rw [← indicator_mul_left]
  rw [integral_indicator measurableSet_Ioo,key_restrict]

theorem future_mem (T : ℝ) (hr : 0 < r) :
    MemLp ((Ioi T).indicator (fun t => Real.exp (-r*t))) 2 measure :=
  (exp_mem hr).indicator measurableSet_Ioi.nullMeasurableSet

def future (T : ℝ) (hr : 0 < r) : Space := (future_mem T hr).toLp _

theorem future_ae (T : ℝ) (hr : 0 < r) :
    future T hr =ᵐ[measure] (Ioi T).indicator (fun t => Real.exp (-r*t)) :=
  (future_mem T hr).coeFn_toLp

theorem future_inner (hT : 0 ≤ T) (hr : 0 < r) {v : Space} {g : ℝ → ℝ}
    (hv : v =ᵐ[measure] g) :
    inner ℝ (future T hr) v = ∫ t in Ioi T, Real.exp (-r*t) * g t := by
  rw [pairing_ae (future_ae T hr) hv]
  simp_rw [← indicator_mul_left]
  rw [integral_indicator measurableSet_Ioi,measure,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hT)]

theorem future_gram (hT : 0 ≤ T) (hr : 0 < r) (hs : 0 < s) :
    Real.exp (r*T) * inner ℝ (future T hr) (kernel s) = Real.exp (-s*T)/(s+r) := by
  rw [future_inner hT hr (kernel_ae hs)]
  simp_rw [← Real.exp_add,← add_mul]
  rw [integral_exp_mul_Ioi (by linarith : -r + -s < 0),← mul_div_assoc,mul_neg,
    ← Real.exp_add,show r*T + (-r + -s)*T = -s*T by ring,← neg_add,neg_div_neg_eq,add_comm r]

end BoundaryControl.Proof.HalfLine
