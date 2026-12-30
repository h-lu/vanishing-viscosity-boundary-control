module

public import Solution.VectorSamples

/-! Norm convergence for every continuous Banach-space valued test on the fixed spectral core. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Distribution

open Spectrum Turning Short Wave Average Edge
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {U W₀ : Set ℝ}


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F G : ℝ → X}


theorem finite_limit (B : Band L a c 0) {D : Finset ℝ} {b : ℝ → ℝ → ℝ}
    (F : ℝ → X) (hb : ∀ x ∈ D, Continuous (b x) ∧ ∀ y, b x y ∈ Icc 0 1) :
    ∃ v, Tendsto (fun p : Stage L a c => vector (fun y => ∑ x ∈ D, b x y • F x) p.set)
      (stages L a c) (𝓝 v) := by
  have ht (x) (hx : x ∈ D) := core_limit B (hb x hx).1 (hb x hx).2
  choose! r hr using ht
  refine ⟨∑ x ∈ D, r x • F x,?_⟩
  simp_rw [vector_finite]
  exact tendsto_finsetSum D fun x hx => (hr x hx).smul_const _

omit [NormedSpace ℝ X] in
theorem norm_close [CompleteSpace X] {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → X}
    (hf : ∀ ε : ℝ, 0 < ε → ∃ v, ∀ᶠ x in l, ‖f x-v‖ ≤ ε) :
    ∃ v, Tendsto f l (𝓝 v) := by
  rw [← cauchy_map_iff_exists_tendsto,Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨v,hv⟩ := hf (ε/3) (by positivity)
  refine ⟨{x : X | ‖x-v‖ ≤ ε/3},hv,?_⟩
  intro x hx y hy
  change ‖x-v‖ ≤ ε/3 at hx
  change ‖y-v‖ ≤ ε/3 at hy
  refine lt_of_le_of_lt (dist_triangle_right x y v) ?_
  rw [dist_eq_norm,dist_eq_norm]
  linarith

theorem vector_limit [CompleteSpace X] (B : Band L a c 0) (hc : ContinuousOn F (core L a)) :
    ∃ v, Tendsto (fun p : Stage L a c => vector F p.set) (stages L a c) (𝓝 v) := by
  obtain ⟨M,hm,h⟩ := bounded B
  apply norm_close
  intro ε hε
  let δ := ε/(2*M)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨D,b,hb,he,hr⟩ := partition hc (compact_core _ _) hd
  let G y := ∑ x ∈ D, b x y • F x
  have hg (y) (hy : y ∈ core L a) : ‖F y-G y‖ ≤ δ :=
    approximation_point F (fun x hx => ((hb _ hx).2 y).1) (he y hy) (hr y hy)
  obtain ⟨v,hv⟩ := finite_limit B F hb
  refine ⟨v,?_⟩
  filter_upwards [h,stage_h.eventually self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hv _ (half_pos hε))] with p hp (hh : 0 < p.h) hj
  rw [dist_eq_norm] at hj
  refine (norm_sub_le_norm_sub_add_norm_sub _ (vector G p.set) _).trans ?_
  have hu := (vector_error hh hd.le p.set hg).trans (mul_le_mul_of_nonneg_right hp hd.le)
  have hx : M*δ = ε/2 := by unfold δ; field_simp
  change ‖vector G p.set-v‖ < ε/2 at hj
  linarith

end BoundaryControl.Proof.Endpoint.Distribution
