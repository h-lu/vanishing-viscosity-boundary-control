module

public import Solution.FlowLimit

/-! The spatial profile at fixed terminal energy and its continuity at positive distances on the half-line. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Rescale

open Spectrum Turning Short Edge Distribution HalfLine
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {v₁ v₂ q₁ q₂ u₁ u₂ : ℝ → ℝ}


def model (L : ℝ) (a : ℝ → ℝ) (E t : ℝ) :=
  Real.exp (-p a L*t)*sine (V a L-E) t

theorem model_cont (L : ℝ) (a : ℝ → ℝ) (E : ℝ) :
    Continuous (model L a E) :=
  (show Continuous (fun t => Real.exp (-p a L*t)) by fun_prop).fun_mul (sine_cont _)

theorem model_pos (he : E ∈ core L a) (ht : t ∈ Ioo 0 1) :
    0 < model L a E t :=
  mul_pos (Real.exp_pos _) (sine_pos (by linarith [he.2]) ht)

theorem sine_limit (ht : 0 < t) (hb : Tendsto β l₀ (𝓝 k)) :
    Tendsto (fun i => sine (β i) t) l₀ (𝓝 (sine k t)) := by
  apply difference_limit (q := fun i _ => β i) (w := fun i => cosine (β i)) ht
  · exact Eventually.of_forall fun i => ⟨wave_flow t _,sine_zero _,cosine_zero _⟩
  intro δ hd
  filter_upwards [Metric.tendsto_nhds.mp hb δ hd] with i hi x _
  rw [Real.dist_eq] at hi
  exact hi.le

theorem model_limit (L : ℝ) (a : ℝ → ℝ) (ht : 0 < t) (hb : Tendsto β l₀ (𝓝 E)) :
    Tendsto (fun i => model L a (β i) t) l₀ (𝓝 (model L a E t)) :=
  (sine_limit ht (hb.const_sub (V a L))).const_mul _

end BoundaryControl.Proof.Endpoint.Rescale
