module

public import Solution.ShortBound

/-! Kernel multipliers for delays in the positive spectral coordinate and its reciprocal. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


theorem delay_is_tail (S : Finset ι) (hw : ∀ i, 0 < w i) (hh : 0 < h)
    (b : ι → ℝ) (T : ℝ) :
    ‖packet S w h (delayed w h T b)‖^2 =
      ∫ t in Ioi T, signal S w h b t^2 := by
  rw [norm_square _ (packet_ae S hw hh _),HalfLine.measure,
    ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi T).indicator (fun t => signal S w h b t^2)) T]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),
      indicator_of_mem (show T+t ∈ Ioi T from lt_add_of_pos_right _ ht),delayed_signal]
  rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),
    indicator_of_notMem (show T+t ∉ Ioi T by simpa using ht)]

theorem delay_contracts (S : Finset ι) (hw : ∀ i, 0 < w i) (hh : 0 < h)
    (b : ι → ℝ) (ht : 0 ≤ T) :
    ‖packet S w h (delayed w h T b)‖ ≤ ‖packet S w h b‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [delay_is_tail S hw hh b T,half_split (packet_ae S hw hh b) ht]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

theorem mirror_norm (S : Finset ι) (hw : ∀ i, 0 < w i) (b : ι → ℝ) :
    ‖packet S w 1 b‖ = ‖packet S (fun i => (w i)⁻¹) 1 (fun i => b i*(w i)⁻¹)‖ := by
  have he (i : ι) (_ : i ∈ S) (j : ι) (_ : j ∈ S) :
      inner ℝ (kernel (w i/1)) (kernel (w j/1)) =
      inner ℝ ((w i)⁻¹ • kernel ((w i)⁻¹/1)) ((w j)⁻¹ • kernel ((w j)⁻¹/1)) := by
    have hi := hw i
    have hj := hw j
    rw [real_inner_smul_left,real_inner_smul_right,div_one,div_one,div_one,div_one,
      gram hi hj,gram (inv_pos.mpr hi) (inv_pos.mpr hj)]
    field_simp
    ring
  simpa only [packet,smul_smul] using! combination_norm S _ _ b he

theorem twin_delay (S : Finset ι) (hw : ∀ i, 0 < w i) (b : ι → ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖packet S w 1 (fun i => b i * Real.exp (-w i*u+ -(w i)⁻¹*v))‖ ≤ ‖packet S w 1 b‖ := by
  apply le_trans _ (delay_contracts S hw zero_lt_one b hu)
  rw [mirror_norm S hw,mirror_norm S hw]
  have hx : (fun i => b i * Real.exp (-w i*u + -(w i)⁻¹*v) * (w i)⁻¹) =
      delayed (fun i => (w i)⁻¹) 1 v (fun i => delayed w 1 u b i*(w i)⁻¹) := by
    ext i
    rw [delayed,delayed,div_one,div_one,Real.exp_add]
    ring
  rw [hx]
  exact delay_contracts _ (fun i => inv_pos.mpr (hw i)) zero_lt_one _ hv

end BoundaryControl.Proof.Short
