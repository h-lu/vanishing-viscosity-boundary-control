module

public import Solution.CoreEnergy

/-! Finite continuous weights subordinate to small variation sets for a Banach-space valued test. -/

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


variable {X : Type} [NormedAddCommGroup X] {F G : ℝ → X}


theorem single_weight (hc : ContinuousOn F U) (he : 0 < ε) (x : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ y, f y ∈ Icc 0 1) ∧
      (x ∈ U → ∀ᶠ y in 𝓝 x, f y = 1) ∧
      ∀ y ∈ U, f y ≠ 0 → ‖F x-F y‖ ≤ ε := by
  by_cases hx : x ∈ U
  · obtain ⟨V,hV,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((hc x hx).tendsto (Metric.ball_mem_nhds _ he))
    obtain ⟨s,t,hs,ht⟩ := compact_around (show ∀ᶠ y in 𝓝 x, y ∈ V from hV)
    obtain ⟨b,hb,hl,hd,h⟩ := bump hs
    refine ⟨b,hb,hl,fun _ => h,fun y hy hm => ?_⟩
    have h' := ho (show y ∈ V ∩ U from ⟨ht _ (hd _ hm),hy⟩)
    exact le_of_lt (by simpa only [Set.mem_preimage,Metric.mem_ball,dist_comm (F y),
      dist_eq_norm] using h')
  exact ⟨fun _ => 0,continuous_const,fun _ => ⟨le_rfl,zero_le_one⟩,
    fun h => (hx h).elim,fun _ _ he => (he rfl).elim⟩

theorem partition (hc : ContinuousOn F U) (hu : IsCompact U) (he : 0 < ε) :
    ∃ (S : Finset ℝ) (b : ℝ → ℝ → ℝ),
      (∀ x ∈ S, Continuous (b x) ∧ ∀ y, b x y ∈ Icc 0 1) ∧
      (∀ y ∈ U, (∑ x ∈ S, b x y) = 1) ∧
      (∀ y ∈ U, ∀ x ∈ S, b x y ≠ 0 → ‖F x-F y‖ ≤ ε) := by
  choose f hf h₁ h₂ h₃ using single_weight hc he
  obtain ⟨S,_,hs⟩ := hu.elim_nhds_subcover (fun x => {y | f x y = 1}) h₂
  let d y := ∑ x ∈ S, f x y
  have hd : Continuous d := continuous_finsetSum _ fun x _ => hf x
  have hp (y) : 0 < max 1 (d y) := zero_lt_one.trans_le (le_max_left _ _)
  have hl (x) (hx : x ∈ S) (y) : f x y ≤ d y :=
    Finset.single_le_sum (f := fun t => f t y) (fun t _ => (h₁ _ _).1) hx
  refine ⟨S,fun x y => f x y / max 1 (d y),fun x hx => ⟨(hf x).div
    (continuous_const.max hd) (fun y => (hp y).ne'),fun y =>
      ⟨div_nonneg (h₁ x y).1 (hp _).le,(div_le_one (hp _)).mpr
        ((hl x hx y).trans (le_max_right _ _))⟩⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hs hy)
    have h' : f x y = 1 := h
    have hj : 1 ≤ d y := h' ▸ hl x hx y
    rw [← Finset.sum_div,max_eq_right hj]
    exact div_self (zero_lt_one.trans_le hj).ne'
  exact fun y hy x _ hx => h₃ x y hy (fun h => hx (by simp [h]))

end BoundaryControl.Proof.Endpoint.Distribution
