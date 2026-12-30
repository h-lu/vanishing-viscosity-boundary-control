module

public import Solution.MovingLevel

/-! Stability of the spectral integral under a joint limit along viscosity-dependent eigenlevels. -/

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


def movingVector (A : Moving L a c → X) (S : Finset (Level L a c h)) :=
  ∑ i ∈ inside S, Endpoint.weighted i • A ⟨h,i⟩

theorem moving_error (B : Band L a c 0) (hc : ContinuousOn F (core L a))
    {A : Moving L a c → X} (ha : ∀ E ∈ core L a, Tendsto A (Moving.near L a c E) (𝓝 (F E))) :
    Tendsto (fun p : Stage L a c => movingVector A p.set-vector F p.set)
      (stages L a c) (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := bounded B
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(2*M)
  have hd : 0 < δ := by unfold δ; positivity
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h, i.energy ∈ core L a →
      ‖A ⟨h,i⟩-F i.energy‖ ≤ δ := by
    apply Moving.uniform (P := fun u => ‖A u-F u.i.energy‖ ≤ δ)
    intro E hE
    have ht := ((ha _ hE).sub ((hc E hE).tendsto.comp (Moving.point (c := c)))).norm
    rw [sub_self,norm_zero] at ht
    exact ht.eventually_le_const hd
  filter_upwards [stage_h.eventually hh,stage_h.eventually self_mem_nhdsWithin,hm]
    with p hp (ht : 0 < p.h) hu
  rw [dist_zero_right,movingVector,vector,← Finset.sum_sub_distrib]
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (show inside p.set ⊆ p.set from
    Finset.filter_subset _ _) (fun i _ _ => weighted_nonneg ht i)
  have h₂ : M*δ < ε := by unfold δ; field_simp; linarith
  refine lt_of_le_of_lt ?_ ((mul_le_mul_of_nonneg_right (h₁.trans hu) hd.le).trans_lt h₂)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg ht i)]
  exact mul_le_mul_of_nonneg_left (hp i (Finset.mem_filter.mp hi).2) (weighted_nonneg ht i)

theorem moving_law [CompleteSpace X] (B : Band L a c 0) (hc : ContinuousOn F (core L a))
    {A : Moving L a c → X} (ha : ∀ E ∈ core L a, Tendsto A (Moving.near L a c E) (𝓝 (F E)))
    (P : X →L[ℝ] ℝ) (hp : ∀ E ∈ core L a, 0 < P (F E)) :
    ∃ v, Tendsto (fun p : Stage L a c => movingVector A p.set) (stages L a c) (𝓝 v) ∧
      (0 < ‖v‖ ↔ 0 < volume (Z L a)) := by
  obtain ⟨v,hv,he⟩ := vector_law B hc P hp
  refine ⟨v,?_,he⟩
  simpa only [sub_add_cancel,zero_add] using (moving_error B hc ha).add hv

end BoundaryControl.Proof.Endpoint.Distribution
