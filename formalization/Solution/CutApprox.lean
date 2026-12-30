module

public import Solution.SmallRegion

/-! Approximation by regular tests with simultaneous control of the mass and the measure of omitted contacts. -/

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


theorem small_test (hs : Small L a c U ε) (hg : ∀ t, g t ∈ Icc 0 M)
    (hu : Function.support g ⊆ U) (hm : 0 < M) :
    ∀ᶠ p in stages L a c, sampled g p.set ≤ ε*M := by
  rw [stages_iff]
  unfold Small at hs
  filter_upwards [hs,self_mem_nhdsWithin] with h ha (hh : 0 < h)
  refine Eventually.of_forall fun S => ?_
  let T := S.filter fun i => i.energy ∈ U
  have hi := ha T (fun i hi => (Finset.mem_filter.mp hi).2)
  have ht : sampled g S = sampled g T := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hj hn
    have hz : g i.energy = 0 :=
      not_ne_iff.mp fun h => hn (Finset.mem_filter.mpr ⟨hj,hu h⟩)
    rw [hz,mul_zero]
  change sampled g S ≤ _
  rw [ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi hm.le)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg _).2 (weighted_nonneg hh _)

variable (B : Band L a c 0)
include B


theorem approximation (hc : Continuous f) (hf : ∀ x, f x ∈ Icc 0 M) (hm : 0 < M)
    (he : 0 < ε) :
    ∃ g : ℝ → ℝ, Law L a c g ∧ (∀ x, g x ∈ Icc 0 (f x)) ∧
    volume (Function.support f ∩ Z L a) ≤
      volume (Function.support g ∩ Z L a) + ENNReal.ofReal ε ∧
    ∀ᶠ p in stages L a c, sampled f p.set - sampled g p.set ≤ (ε+ε)*M := by
  obtain ⟨U,ho,he',hv,hs⟩ := small_region B he
  have hz := Z_compact B.hL B.ha.continuousOn (low B)
  obtain ⟨b,hb,hc',hk,hb'⟩ := regular_cover B (hz.diff ho) sdiff_subset he'
  let g x := b x*f x
  have hg (x) : g x ∈ Icc 0 (f x) :=
    ⟨mul_nonneg (hc' x).1 (hf x).1,mul_le_of_le_one_left (hf x).1 (hc' x).2⟩
  refine ⟨g,hb' f hc (fun x => (hf x).1),hg,?_,?_⟩
  · have hj : Function.support f ∩ Z L a ⊆ (Function.support g ∩ Z L a) ∪ U := by
      rintro x ⟨hx,hh⟩
      by_cases hl : x ∈ U
      · exact Or.inr hl
      exact Or.inl ⟨show b x*f x ≠ 0 by rwa [(hk x ⟨hh,hl⟩).self_of_nhds,one_mul],hh⟩
    exact (measure_mono hj).trans ((measure_union_le _ _).trans (add_le_add le_rfl hv))
  let W := interior {x | b x = 1}
  have hj : Z L a ⊆ U ∪ W := fun x hx =>
    or_iff_not_imp_left.mpr fun hl => mem_interior_iff_mem_nhds.mpr (hk x ⟨hx,hl⟩)
  have hs' := small_union hs (small_compl B (ho.union isOpen_interior) hj he)
  have ht : Function.support (fun x => f x - g x) ⊆ U ∪ (U ∪ W)ᶜ := by
    intro x hx
    by_cases hl : x ∈ U
    · exact Or.inl hl
    refine Or.inr fun h => hx ?_
    have hp : b x = 1 := interior_subset (h.resolve_left hl)
    simp [g,hp]
  have ha := small_test hs' (fun x => ⟨sub_nonneg.mpr (hg x).2,
    (sub_le_self _ (hg x).1).trans (hf x).2⟩) ht hm
  simpa only [sampled_sub] using ha

end BoundaryControl.Proof.Endpoint.Distribution
