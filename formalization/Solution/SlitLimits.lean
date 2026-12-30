module

public import Solution.TraceDensity

/-! Convergence of the shifted inverse frequencies and the two-parameter logarithmic product. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


def ratioLog (Ω R E : ℝ) := Real.log ((radius Ω E+R)/E)
def gross (S : Finset (Level L a c h)) (Ω R : ℝ) :=
  h * ∑ i ∈ S, ratioLog Ω R i.energy
def span (S : Finset (Level L a c h)) (Ω : ℝ) :=
  spanTime S (radius Ω ∘ Level.energy) h

def spanLimit (L : ℝ) (a c : ℝ → ℝ) (Ω : ℝ) :=
  (stages L a c).limUnder (fun x => span x.set Ω)

def grossLimit (L : ℝ) (a c : ℝ → ℝ) (Ω R : ℝ) :=
  (stages L a c).limUnder (fun x => gross x.set Ω R)

def scaledRadius (Ω y : ℝ) := Real.sqrt (1+(Ω*y)^2)
def scaledLog (Ω R y : ℝ) := Real.log (scaledRadius Ω y + R*y)

theorem scaled_pos (Ω y : ℝ) : 0 < scaledRadius Ω y := by
  unfold scaledRadius; positivity

theorem scaled_eq (Ω : ℝ) (he : 0 < E) : scaledRadius Ω E⁻¹ = radius Ω E / E := by
  have hx : 1+(Ω*E⁻¹)^2 = (E^2+Ω^2)/E^2 := by field_simp
  rw [scaledRadius,hx,Real.sqrt_div (by positivity),Real.sqrt_sq he.le]
  rfl

theorem scaled_log_cont (Ω : ℝ) (hr : 0 ≤ R) :
    ContinuousOn (dslope (scaledLog Ω R) 0) (range L a) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  by_cases h : y = 0
  · rw [h,continuousAt_dslope_same]
    have h₁ : 1 + (Ω*(0:ℝ))^2 ≠ 0 := by norm_num
    have h₂ : Real.sqrt (1+(Ω*(0:ℝ))^2) + R*0 ≠ 0 := by norm_num
    unfold scaledLog scaledRadius
    fun_prop
  rw [continuousAt_dslope_of_ne h]
  have hn := (add_pos_of_pos_of_nonneg (scaled_pos Ω y) (mul_nonneg hr hy.1)).ne'
  unfold scaledLog
  have hc : Continuous (scaledRadius Ω) := by unfold scaledRadius; fun_prop
  fun_prop

theorem gross_limit (B : Band L a c 0) (Ω : ℝ) (hr : 0 ≤ R) :
    Tendsto (fun x : Stage L a c => gross x.set Ω R)
      (stages L a c) (𝓝 (grossLimit L a c Ω R)) := by
  obtain ⟨v,hv⟩ := converges_cont B (scaled_log_cont Ω hr)
  apply tendsto_nhds_limUnder
  refine ⟨v,hv.congr' ?_⟩
  filter_upwards [staged B] with x hx
  obtain ⟨G⟩ := hx
  rw [gross,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := G.positive i
  rw [dslope_of_ne _ (inv_pos.mpr he).ne',slope_def_field,scaledLog,scaledLog,
    scaled_eq Ω he,show scaledRadius Ω 0 = 1 by simp [scaledRadius],
    mul_zero,add_zero,Real.log_one,sub_zero,sub_zero,← div_eq_mul_inv R,
    ← add_div,ratioLog]
  field_simp

theorem span_limit (B : Band L a c 0) (Ω : ℝ) :
    Tendsto (fun x : Stage L a c => span x.set Ω)
      (stages L a c) (𝓝 (spanLimit L a c Ω)) := by
  have hc : Continuous (fun y => 2 / scaledRadius Ω y) :=
    continuous_const.div (by unfold scaledRadius; fun_prop) (fun y => (scaled_pos Ω y).ne')
  obtain ⟨v,hv⟩ := converges_cont B hc.continuousOn
  apply tendsto_nhds_limUnder
  refine ⟨v,hv.congr' ?_⟩
  filter_upwards [staged B] with x hx
  obtain ⟨G⟩ := hx
  rw [span,spanTime,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := G.positive i
  simp only [scaled_eq Ω he,Function.comp_apply]
  field_simp

end BoundaryControl.Proof.Short
