module

public import Solution.CutApprox

/-! Global weak convergence and the exact positive-measure test, including the terminal endpoint. -/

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


variable (B : Band L a c 0)
include B


theorem convergence (hc : Continuous f) (hf : ∀ x, f x ∈ Icc 0 M) (hm : 0 < M) :
    ∃ r : ℝ, Tendsto (fun p : Stage L a c => sampled f p.set) (stages L a c) (𝓝 r) := by
  apply converge_close
  intro ε hε
  let δ := ε/(6*M)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,⟨r,hr,_⟩,hg,_,ht⟩ := approximation B hc hf hm hd
  refine ⟨r,?_⟩
  filter_upwards [ht,stage_h.eventually self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hr _ (half_pos hε))] with p hp (hh : 0 < p.h) hj
  rw [Real.dist_eq] at hj
  have he : (δ+δ)*M = ε/3 := by unfold δ; field_simp; ring
  rw [he] at hp
  refine (abs_sub_le _ (sampled g p.set) _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (sampled_le hh (fun x => (hg x).2) p.set))]
  linarith

theorem contact_law (hc : Continuous f) (hf : ∀ x, f x ∈ Icc 0 M) (hm : 0 < M) :
    Law L a c f := by
  obtain ⟨r,hr⟩ := convergence B hc hf hm
  refine ⟨r,hr,?_⟩
  constructor
  · intro hp
    let δ := r/(4*M)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨g,⟨s,hs,hz⟩,hg,_,ht⟩ := approximation B hc hf hm hd
    have he : (δ+δ)*M = r/2 := by unfold δ; field_simp; ring
    have hj := le_of_tendsto (hr.sub hs) ht
    have hl : Function.support g ∩ Z L a ⊆ Function.support f ∩ Z L a := by
      rintro x ⟨hx,hh⟩
      exact ⟨fun h => hx (le_antisymm ((hg x).2.trans_eq h) (hg x).1),hh⟩
    exact (hz.mp (by linarith)).trans_le (measure_mono hl)
  intro hv
  obtain ⟨δ,_,hd,hv'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hv
  obtain ⟨g,⟨s,hs,hz⟩,hg,hl,_⟩ := approximation B hc hf hm (ENNReal.ofReal_pos.mp hd)
  have hp : 0 < volume (Function.support g ∩ Z L a) := by
    by_contra! he
    rw [nonpos_iff_eq_zero.mp he,zero_add] at hl
    exact hv'.not_ge hl
  exact (hz.mpr hp).trans_le (limit_le (fun x => (hg x).2) hs hr)

theorem total :
    ∃ r : ℝ, 0 ≤ r ∧ (0 < r ↔ 0 < volume (Z L a)) ∧
    Tendsto (fun p : Stage L a c => ∑ i ∈ p.set, Endpoint.weighted i)
      (stages L a c) (𝓝 r) := by
  obtain ⟨r,hr,hv⟩ := contact_law B (f := fun _ => 1) continuous_const
    (fun _ => ⟨zero_le_one,le_rfl⟩) one_pos
  refine ⟨r,limit_nonneg (fun _ => zero_le_one) hr,?_,?_⟩
  · simpa [show Function.support (fun _ : ℝ => (1:ℝ)) = Set.univ by ext; simp] using hv
  simpa only [sampled,mul_one] using hr

end BoundaryControl.Proof.Endpoint.Distribution
