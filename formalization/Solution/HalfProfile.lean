module

public import Solution.ReversedPoint

/-! Dominated convergence in the real half-line L² space for pointwise controlled representatives. -/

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


def vector (f : ℝ → ℝ) : HalfLine.Space :=
  if hf : MemLp f 2 HalfLine.measure then hf.toLp f else 0

theorem vector_ae (hf : MemLp f 2 HalfLine.measure) : vector f =ᵐ[HalfLine.measure] f := by
  rw [vector,dite_eq_left hf]
  exact hf.coeFn_toLp

theorem positive_ae : ∀ᵐ x ∂HalfLine.measure, 0 < x :=
  ae_restrict_mem measurableSet_Ioi

theorem dominated [l₀.IsCountablyGenerated] {F : ι → ℝ → ℝ} {w : ℝ → ℝ}
    (hw : MemLp w 2 HalfLine.measure) (hg : MemLp g 2 HalfLine.measure)
    (hf : ∀ᶠ i in l₀, MemLp (F i) 2 HalfLine.measure)
    (hb : ∀ᶠ i in l₀, ∀ t : ℝ, 0 < t → |F i t-g t| ≤ w t)
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun i => F i t) l₀ (𝓝 (g t))) :
    Tendsto (fun i => vector (F i)) l₀ (𝓝 (vector g)) := by
  have ha : Tendsto (fun i => ∫ t, (F i t-g t)^2 ∂HalfLine.measure) l₀
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂HalfLine.measure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => w t^2) _ _ hw.integrable_sq
    · filter_upwards [positive_ae] with t h
      simpa using! (((ht t h).sub_const (g t)).pow 2)
    · filter_upwards [hf] with i hi
      exact (hi.sub hg).integrable_sq.aestronglyMeasurable
    filter_upwards [hb] with i hi
    filter_upwards [positive_ae] with t h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi t h) 2
  rw [integral_zero] at ha
  have hj := ha.sqrt
  rw [Real.sqrt_zero] at hj
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hj.congr' ?_
  filter_upwards [hf] with i hi
  have h : vector (F i)-vector g =ᵐ[HalfLine.measure] (fun t => F i t-g t) := by
    filter_upwards [Lp.coeFn_sub (vector (F i)) (vector g),vector_ae hi,vector_ae hg] with x hp hu hv
    rw [hp,Pi.sub_apply,hu,hv]
  rw [← norm_square _ h,Real.sqrt_sq (norm_nonneg _)]

end BoundaryControl.Proof.Endpoint.Rescale
