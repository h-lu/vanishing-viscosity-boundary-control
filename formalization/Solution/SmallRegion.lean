module

public import Solution.RegularCover

/-! Cutting away an arbitrarily small region in both Lebesgue measure and the spectral weights. -/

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


def Small (L : ℝ) (a c : ℝ → ℝ) (U : Set ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h), (∀ i ∈ S, i.energy ∈ U) →
    (∑ i ∈ S, Endpoint.weighted i) ≤ ε

theorem small_union (hu : Small L a c U ε) (hw : Small L a c W₀ η) :
    Small L a c (U ∪ W₀) (ε+η) := by
  unfold Small at *
  filter_upwards [hu,hw] with h ha hb S hs
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i.energy ∈ U)]
  refine add_le_add (ha _ (fun i hi => (Finset.mem_filter.mp hi).2)) (hb _ ?_)
  intro i hi
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
  exact (hs i hi).resolve_left hn

theorem small_mono (hs : Small L a c U ε) (hw : W₀ ⊆ U) : Small L a c W₀ ε :=
  Eventually.mono hs (fun _ h S hj => h S (fun _ hi => hw (hj _ hi)))

variable (B : Band L a c 0)
include B


theorem small_compl (ho : IsOpen U) (hu : Z L a ⊆ U) (he : 0 < ε) :
    Small L a c Uᶜ ε := by
  unfold Small
  filter_upwards [outside B ho hu he,Ioc_mem_nhdsGT zero_lt_one] with h ht hh S hs
  exact (Finset.sum_le_sum (fun i (_ : i ∈ S) =>
    mul_le_of_le_one_left (charge_nonneg i) hh.2)).trans (ht S hs)

theorem small_region (he : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ V a L ∉ Z L a \ U ∧
      volume U ≤ ENNReal.ofReal ε ∧ Small L a c U ε := by
  by_cases hz : V a L ∈ Z L a
  · obtain ⟨δ,hd,ha⟩ := no_atom B hz he
    let r := min δ (ε/2)
    have hr : 0 < r := lt_min hd (half_pos he)
    have hl : r ≤ δ := min_le_left _ _
    have hu : r ≤ ε/2 := min_le_right _ _
    refine ⟨Ioo (V a L-r) (V a L+r),isOpen_Ioo,
      fun h => h.2 ⟨by linarith,by linarith⟩,?_,?_⟩
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    unfold Small
    filter_upwards [ha] with h hi S hs
    apply hi
    intro i hj
    rw [abs_le]
    constructor <;> linarith [(hs i hj).1,(hs i hj).2]
  refine ⟨∅,isOpen_empty,fun h => hz h.1,by simp,?_⟩
  unfold Small
  filter_upwards with h S hs
  have h : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => hs i hi)
  simpa [h] using he.le

end BoundaryControl.Proof.Endpoint.Distribution
