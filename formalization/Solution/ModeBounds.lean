module

public import Solution.ModeOperator

/-! Uniform bounds on the rank-one operators and their compact-energy integral. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Response

open Spectrum Turning Short Edge Distribution HalfLine Rescale InnerProductSpace
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {z₀ z₁ : HalfLine.Space}
variable {b₀ : Level L a c h → ℝ} {u₀ : Modes L a c h}


variable (B : Band L a c 0)
include B


theorem column_bound (G : Gapped L a c h) (hd : Gain L a d) (i : Level L a c h) :
    ‖column i‖ ≤ B.pref*‖kernel d‖ := by
  have he : m L a/2 ≤ i.energy := by simpa [Band.gap] using G.energy i
  apply le_of_sq_le_sq _ (mul_nonneg B.pref_pos.le (norm_nonneg _))
  rw [norm_square _ (column_ae G.H i),mul_pow,norm_square _ (kernel_ae hd.1),
    ← integral_const_mul]
  refine integral_mono_ae (full_mem G.H i).integrable_sq
    ((exp_mem hd.1).integrable_sq.const_mul _) (Eventually.of_forall fun t => ?_)
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (full_decay B G hd he t) 2

theorem actual_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, Gapped L a c h →
    ∀ i : Level L a c h, ‖actual B ⟨h,i⟩‖ ≤ C := by
  obtain ⟨d,hd⟩ := gain_exists B
  have hp := B.pref_pos
  refine ⟨B.pref*(B.pref*‖kernel d‖*‖kernel (m L a/2)‖),by positivity,?_⟩
  intro h G i
  have he : m L a/2 ≤ i.energy := by simpa [Band.gap] using G.energy i
  have hk : ‖kernel i.energy‖ ≤ ‖kernel (m L a/2)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hl := half_pos (low B)
    rw [kernel_norm_sq (G.positive i),kernel_norm_sq hl]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hv := Amplitude.value_bound B (show Gapped L a c h from ⟨B,G.hh,G.bound⟩)
    (G.positive i).le
  rw [actual,norm_smul,Real.norm_eq_abs,abs_of_pos hv.1,norm_rankOne]
  exact mul_le_mul hv.2 (mul_le_mul (column_bound B G hd i) hk (norm_nonneg _)
    (by positivity)) (by positivity) hp.le

theorem integral_limit :
    ∃ A : Operator, Tendsto (fun p : Stage L a c => movingVector (actual B) p.set)
      (stages L a c) (𝓝 A) ∧ (0 < ‖A‖ ↔ 0 < volume (Z L a)) :=
  moving_law B (target_cont B) (fun _ => actual_limit B) test (fun _ => target_pos B)

end BoundaryControl.Proof.Endpoint.Response
