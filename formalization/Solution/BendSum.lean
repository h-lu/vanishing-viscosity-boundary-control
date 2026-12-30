module

public import Solution.BendLoop

/-! Closing the contour and evaluating the signed finite sum by its residues. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}

namespace Bend


structure Decay (d : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f domain
  decays : ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ z : ℂ, d ≤ z.re → |z.im| ≤ z.re →
    ‖f z‖ ≤ C*Real.exp (-a*z.re)

theorem vanish (hf : Decay d f) (hd : 1 < d) (he : d < E) :
    Tendsto (fun R => close d R (fun z => f z / (↑E-z))) atTop (𝓝 0) := by
  obtain ⟨C,a,hC,ha,hf⟩ := hf.decays
  have ht : Tendsto (fun R : ℝ => 4 * (C*Real.exp (-a*R))) atTop (𝓝 0) := by
    have hm : Tendsto (fun R : ℝ => -a*R) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using ((Real.tendsto_exp_atBot.comp hm).const_mul C).const_mul 4
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (2*E)] with R hR
  have hpos : 0 < R := by linarith
  have hv (t : ℝ) (ht : t ∈ uIoc (-R) R) :
      ‖I * (f (wallPath d R t) / (↑E - wallPath d R t))‖ ≤ C*Real.exp (-a*R)/(R/2) := by
    rw [uIoc_of_le (by linarith : -R ≤ R)] at ht
    have hq := le_radius d R
    have hle : R/2 ≤ ‖(E:ℂ) - wallPath d R t‖ := by
      apply le_trans _ (abs_re_le_norm _)
      rw [sub_re,ofReal_re,wall_re]
      exact le_abs.mpr (.inr (by linarith))
    rw [norm_mul,norm_I,one_mul,norm_div]
    apply div_le_div₀ (by positivity) _ (by positivity) hle
    apply (hf _ (by rw [wall_re]; exact shift_le_radius _ _)
      (by rw [wall_re,wall_im]; exact (abs_le.mpr ⟨ht.1.le,ht.2⟩).trans hq)).trans
    rw [wall_re]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hq (by linarith))) hC
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hv).trans_eq
  rw [abs_of_pos (by linarith : 0 < R - -R)]
  field_simp
  ring

theorem single (hf : Decay d f) (hd : 1 < d) (he : d < E) :
    Tendsto (fun R => along d R (fun z => f z / (↑E-z))) atTop
      (𝓝 (Contour.residue * f E)) := by
  have ht := (tendsto_const_nhds (x := Contour.residue * f E)).add (vanish hf hd he)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop E] with R hR
  exact (sub_eq_iff_eq_add.mp (loop hf.diff hd he hR)).symm

theorem linear (hf : Decay d f) (hd : 1 < d) (hw : ∀ i ∈ S, d < w i)
    (b : ι → ℝ) (R : ℝ) :
    along d R (fun z => f z * cauchy S w b z) =
      ∑ i ∈ S, (b i:ℂ) * along d R (fun z => f z / (↑(w i)-z)) := by
  have hd' := zero_lt_one.trans hd
  have ht (i : ι) (hi : i ∈ S) :
      IntervalIntegrable (fun t => (b i:ℂ) *
        (tangent d t * (f (path d t) / (↑(w i) - path d t)))) volume (-R) R :=
    (integrable hf.diff (path_cont d) (tangent_cont hd') (inside hd)
      (fun t _ => path_ne (hw i hi) t hd')).const_mul _
  unfold along
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum ht]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [cauchy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem evaluate (hf : Decay d f) (hd : 1 < d) (hw : ∀ i ∈ S, d < w i) (b : ι → ℝ) :
    Tendsto (fun R => along d R (fun z => f z * cauchy S w b z)) atTop
      (𝓝 (Contour.residue * ∑ i ∈ S, (b i:ℂ) * f (w i))) := by
  have ht := tendsto_finsetSum S (fun i hi =>
    (single hf hd (hw i hi)).const_mul (b i:ℂ))
  have eq : (∑ i ∈ S, (b i:ℂ) * (Contour.residue * f (w i))) =
      Contour.residue * ∑ i ∈ S, (b i:ℂ) * f (w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq] at ht
  exact ht.congr (fun R => (linear hf hd hw b R).symm)

end Bend

end BoundaryControl.Proof.Short
