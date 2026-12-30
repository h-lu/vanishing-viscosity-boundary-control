module

public import Solution.EdgeSum

/-! Uniform gap outside any open neighborhood of the contacts, using the compact pair space at jumps. -/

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

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {U W₀ : Set ℝ}


variable (B : Band L a c 0)
include B


theorem pair_le {p : ℝ × ℝ} (hp : p ∈ allowedPairs L a) :
    pairAction L a p ≤ starTime L a*p.2 :=
  (pairAction_le B.hL B.ha.continuousOn hp).trans
    (G_le_star B.hL B.ha.continuousOn (low B) hp.1.2)

theorem pair_gap (ho : IsOpen U) (hu : Z L a ⊆ U) (C : ℝ) (hσ : 0 < σ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p ∈ allowedPairs L a, ∀ t : ℝ, 0 ≤ t →
      p.2+t-2*δ ∉ U → C*δ ≤ starTime L a*p.2-pairAction L a p+σ*t := by
  apply compact_eventually (allowed_compact B.ha.continuousOn)
  intro p hp
  let l := (𝓝[>] (0:ℝ)) ×ˢ 𝓝[allowedPairs L a] p
  have h₁ : Tendsto Prod.fst l (𝓝 (0:ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have h₂ : Tendsto (fun x => x.2.2) l (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds : Tendsto Prod.snd l (𝓝 p))
  have hs : ∀ᶠ x in l, x.2 ∈ allowedPairs L a := tendsto_snd.eventually self_mem_nhdsWithin
  by_cases hz : p.2 ∈ Z L a
  · obtain ⟨s,t,hm,h⟩ := compact_around (ho.eventually_mem (hu hz))
    have hl := h₂.sub (h₁.const_mul 2)
    have hr := hl.add ((h₁.const_mul C).div_const σ)
    simp only [mul_zero,sub_zero,zero_div,add_zero] at hl hr
    filter_upwards [hs,hl.eventually_const_le hm.1,hr.eventually_le_const hm.2]
      with x hx ha hb u hu he
    by_contra! hn
    apply he
    have hd := pair_le B hx
    have hj : u ≤ C*x.1/σ := (le_div_iff₀ hσ).mpr (by linarith)
    exact h _ ⟨by linarith,by linarith⟩
  have hlt : pairAction L a p < starTime L a*p.2 :=
    lt_of_le_of_ne (pair_le B hp) fun he =>
      hz ⟨hp.1.2,le_antisymm (G_le_star B.hL B.ha.continuousOn (low B) hp.1.2)
        (he.symm.trans_le (pairAction_le B.hL B.ha.continuousOn hp))⟩
  have h₃ := ((cont_pairAction B.hL B.ha.continuousOn) p hp).tendsto.comp
    (tendsto_snd (f := 𝓝[>] (0:ℝ)))
  have h₄ := (h₁.const_mul C).eventually_lt ((h₂.const_mul (starTime L a)).sub h₃)
    (by rw [mul_zero]; exact sub_pos.mpr hlt)
  filter_upwards [h₄] with x hx u hu _
  exact hx.le.trans (le_add_of_nonneg_right (mul_nonneg hσ.le hu))

end BoundaryControl.Proof.Endpoint.Distribution
