module

public import Solution.Timing

/-! Energy dependence of the logarithmic product, with its sharp linear penalty at high energy. -/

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


def gain (S : Finset (Level L a c h)) (T Ω E : ℝ) :=
  gross S Ω (radius Ω E) - T*(E+radius Ω E)/2

def gainLimit (L : ℝ) (a c : ℝ → ℝ) (T Ω E : ℝ) :=
  grossLimit L a c Ω (radius Ω E) - T*(E+radius Ω E)/2

theorem gain_limit (B : Band L a c 0) (T Ω E : ℝ) :
    Tendsto (fun x : Stage L a c => gain x.set T Ω E)
      (stages L a c) (𝓝 (gainLimit L a c T Ω E)) :=
  (gross_limit B Ω (radius_nonneg Ω E)).sub_const _

theorem gain_zero (hΩ : 0 ≤ Ω) :
    gainLimit L a c T Ω 0 = baseGain L a c T Ω := by
  simp [gainLimit,radius,Real.sqrt_sq hΩ,baseGain]

theorem ratio_increment (Ω : ℝ) (he : 0 < E) (hr : 0 ≤ r) (hs : r ≤ s) :
    0 ≤ ratioLog Ω s E - ratioLog Ω r E ∧
      ratioLog Ω s E - ratioLog Ω r E ≤ (s-r)/2 * (2/radius Ω E) := by
  have hv := he.trans_le (le_radius Ω E)
  have ht : 0 ≤ s := hr.trans hs
  unfold ratioLog
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith) he.le))
  rw [← Real.log_div (by positivity) (by positivity), div_div_div_cancel_right₀ he.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  nlinarith

theorem gross_increment (G : Gapped L a c h) (S : Finset (Level L a c h)) (Ω : ℝ)
    (hr : 0 ≤ r) (hs : r ≤ s) :
    gross S Ω r ≤ gross S Ω s ∧
      gross S Ω s - gross S Ω r ≤ (s-r)/2 * span S Ω := by
  have hh := G.hh
  constructor
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      sub_nonneg.mp (ratio_increment Ω (G.positive i) hr hs).1) hh.le
  rw [gross,gross,← mul_sub,← Finset.sum_sub_distrib,span,spanTime,
    mul_left_comm _ h,Finset.mul_sum S _ ((s-r)/2)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    (ratio_increment Ω (G.positive i) hr hs).2) hh.le

theorem gain_increment (G : Gapped L a c h) (ht : 0 < T) (hp : span S Ω ≤ T)
    (hr : 0 ≤ r) (hs : r ≤ s) :
    gain S T Ω r - T*(s-r) ≤ gain S T Ω s ∧
      gain S T Ω s ≤ gain S T Ω r - T*(s-r)/2 := by
  have h₁ := radius_energy_mono hr hs Ω
  obtain ⟨h₂,h₃⟩ := gross_increment G S Ω (radius_nonneg _ _) h₁
  unfold gain
  constructor
  · linarith only [h₂,mul_le_mul_of_nonneg_left (radius_energy_inc hr hs Ω) ht.le]
  linarith only [h₃,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h₁)]

namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem span_le (B : Band L a c 0) :
    ∀ᶠ x in stages L a c, span x.set Ω ≤ T := (span_limit B Ω).eventually_le_const J.high

theorem gain_inc (B : Band L a c 0) (hr : 0 ≤ r) (hs : r ≤ s) :
    gainLimit L a c T Ω r - T*(s-r) ≤ gainLimit L a c T Ω s ∧
      gainLimit L a c T Ω s ≤ gainLimit L a c T Ω r - T*(s-r)/2 := by
  have h₁ := gain_limit B T Ω r
  have h₂ := gain_limit B T Ω s
  have hv := ((staged B).and (J.span_le B)).mono
    fun x hx => gain_increment hx.1.some J.ht hx.2 hr hs
  exact ⟨le_of_tendsto_of_tendsto (h₁.sub_const _) h₂ (hv.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto h₂ (h₁.sub_const _) (hv.mono fun _ h => h.2)⟩

end Timing

end BoundaryControl.Proof.Short
