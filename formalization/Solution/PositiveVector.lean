module

public import Solution.VectorLimit

/-! A strictly positive continuous linear test prevents cancellation in the limiting operator. -/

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


theorem vector_upper (hh : 0 < h) (S : Finset (Level L a c h))
    (hf : ∀ E ∈ core L a, ‖F E‖ ≤ M) :
    ‖vector F S‖ ≤ (∑ i ∈ inside S, Endpoint.weighted i)*M := by
  rw [vector,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg hh i)]
  exact mul_le_mul_of_nonneg_left (hf _ (Finset.mem_filter.mp hi).2) (weighted_nonneg hh i)

theorem vector_lower (hh : 0 < h) (S : Finset (Level L a c h)) (P : X →L[ℝ] ℝ)
    (hf : ∀ E ∈ core L a, k < P (F E)) :
    (∑ i ∈ inside S, Endpoint.weighted i)*k ≤ P (vector F S) := by
  rw [vector,map_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hf _ (Finset.mem_filter.mp hi).2).le (weighted_nonneg hh i)

theorem vector_law [CompleteSpace X] (B : Band L a c 0) (hc : ContinuousOn F (core L a))
    (P : X →L[ℝ] ℝ) (hp : ∀ E ∈ core L a, 0 < P (F E)) :
    ∃ v, Tendsto (fun p : Stage L a c => vector F p.set) (stages L a c) (𝓝 v) ∧
      (0 < ‖v‖ ↔ 0 < volume (Z L a)) := by
  obtain ⟨v,hv⟩ := vector_limit B hc
  obtain ⟨r,hr,he,ht⟩ := core_total B
  obtain ⟨M,hM⟩ := (compact_core L a).exists_bound_of_continuousOn hc
  have hl : m L a/2 ≤ V a L+1 :=
    ((half_lt_self (low B)).le.trans (m_le B.ha.continuousOn
      (right_mem_Icc.mpr B.hL.le))).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨k,hk,h⟩ := compact_min hl (P.continuous.comp_continuousOn hc) hp
  refine ⟨v,hv,?_⟩
  rw [← he]
  have hh : ∀ᶠ p in stages L a c, 0 < p.h := stage_h.eventually self_mem_nhdsWithin
  constructor
  · intro h₁
    have h₂ := le_of_tendsto_of_tendsto hv.norm (ht.mul_const M)
      (hh.mono fun p hi => vector_upper hi _ hM)
    exact lt_of_le_of_ne hr (fun e => by rw [← e,zero_mul] at h₂; exact h₁.not_ge h₂)
  intro h₁
  have h₂ := le_of_tendsto_of_tendsto (ht.mul_const k) ((P.continuous.tendsto v).comp hv)
    (hh.mono fun p hi => vector_lower hi _ P h)
  apply norm_pos_iff.mpr
  intro hz
  rw [hz,map_zero] at h₂
  exact (mul_pos h₁ hk).not_ge h₂

end BoundaryControl.Proof.Endpoint.Distribution
