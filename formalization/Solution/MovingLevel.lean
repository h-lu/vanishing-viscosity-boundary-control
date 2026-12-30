module

public import Solution.PositiveVector

/-! Joint limits along actual levels with viscosity tending to zero and energy tending to a point in the compact core. -/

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


structure Moving (L : ℝ) (a c : ℝ → ℝ) where
  h : ℝ
  i : Level L a c h

namespace Moving

def loc (u : Moving L a c) := (u.h,u.i.energy)
def near (L : ℝ) (a c : ℝ → ℝ) (E : ℝ) : Filter (Moving L a c) :=
  comap loc ((𝓝[>] (0:ℝ)) ×ˢ 𝓝[core L a] E)

instance (L : ℝ) (a c : ℝ → ℝ) (E : ℝ) : (near L a c E).IsCountablyGenerated := by
  unfold near
  infer_instance

theorem joint : Tendsto loc (near L a c E) ((𝓝[>] 0) ×ˢ 𝓝[core L a] E) := tendsto_comap

theorem small : Tendsto Moving.h (near L a c E) (𝓝[>] 0) := joint.fst
theorem zero : Tendsto Moving.h (near L a c E) (𝓝 0) := small.mono_right nhdsWithin_le_nhds

theorem point : Tendsto (fun u => u.i.energy) (near L a c E) (𝓝[core L a] E) := joint.snd

theorem energy : Tendsto (fun u => u.i.energy) (near L a c E) (𝓝 E) :=
  point.mono_right nhdsWithin_le_nhds

theorem gap (B : Band L a c 0) :
    ∀ᶠ u in near L a c E, Nonempty (Gapped L a c u.h) :=
  small.eventually (gapped_eventually B)

theorem uniform {P : Moving L a c → Prop}
    (hp : ∀ E ∈ core L a, ∀ᶠ u in near L a c E, P u) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h, i.energy ∈ core L a → P ⟨h,i⟩ := by
  have hl : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ core L a, ∀ u : Moving L a c,
      loc u = (h,x) → P u := by
    apply compact_eventually (compact_core _ _)
    intro E he
    exact eventually_comap.mp (hp E he)
  exact hl.mono (fun h hh i hi => hh _ hi ⟨h,i⟩ rfl)

end Moving

end BoundaryControl.Proof.Endpoint.Distribution
