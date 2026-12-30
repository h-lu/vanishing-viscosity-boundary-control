module

public import Solution.HalfProfileLimit

/-! A common positive spatial test on the entire compact energy core, including slightly oscillatory levels. -/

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


def unitCut := (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ))

def probe := vector unitCut

theorem probe_ae : probe =ᵐ[HalfLine.measure] unitCut := by
  apply vector_ae
  rw [unitCut,memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,key_restrict]
  exact memLp_const _

theorem probe_pos (B : Band L a c 0) (he : E ∈ core L a) :
    0 < inner ℝ probe (profile L a E) := by
  have hi : Integrable (model L a E) (dx 1) := integrable_dx (model_cont _ _ _).continuousOn
  have hp : 0 ≤ᵐ[dx 1] model L a E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (model_pos he ht).le
  have hx : Ioo (0:ℝ) 1 ⊆ Function.support (model L a E) :=
    fun _ ht => (model_pos he ht).ne'
  have hj : 0 < ∫ t, model L a E t ∂dx 1 := by
    rw [integral_pos_iff_support_of_nonneg_ae hp hi,dx,
      Measure.restrict_apply' measurableSet_Ioo,inter_eq_self_of_subset_right hx,Real.volume_Ioo]
    simp
  rw [pairing_ae probe_ae (profile_ae B he)]
  have hh : (fun t => unitCut t*model L a E t) = (Ioo 0 1).indicator (model L a E) := by
    ext t
    by_cases ht : t ∈ Ioo (0:ℝ) 1 <;> simp [unitCut,ht]
  rw [hh,integral_indicator measurableSet_Ioo,key_restrict]
  exact hj

theorem kernel_limit (he : 0 < E) (hb : Tendsto β l₀ (𝓝 E)) :
    Tendsto (fun i => kernel (β i)) l₀ (𝓝 (kernel E)) := by
  have hp : 0 < E+E := by positivity
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div (hb.add hb) hp.ne'
  have hj := (tendsto_const_nhds (x := (1:ℝ))).div (hb.add_const E) hp.ne'
  have ha := ((ht.sub (hj.const_mul 2)).add_const (1/(E+E))).sqrt
  rw [show (1:ℝ)/(E+E)-2*(1/(E+E))+1/(E+E) = 0 by ring,Real.sqrt_zero] at ha
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ha.congr' ?_
  filter_upwards [hb.eventually_const_lt he] with i hi
  rw [← Real.sqrt_sq (norm_nonneg (kernel (β i)-kernel E)),norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,gram hi hi,gram he he,gram hi he]
  rfl

end BoundaryControl.Proof.Endpoint.Rescale
