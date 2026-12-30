module

public import Solution.BarrierSmooth

/-! Compact uniformization for joint limits with a moving parameter. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}


theorem compact_eventually {ι X : Type} [TopologicalSpace X] {l : Filter ι} {J : Set X}
    {P : ι → X → Prop} (hc : IsCompact J)
    (h : ∀ x ∈ J, ∀ᶠ p in l ×ˢ 𝓝[J] x, P p.1 p.2) :
    ∀ᶠ i in l, ∀ x ∈ J, P i x := by
  refine hc.induction_on (p := fun K => ∀ᶠ i in l, ∀ x ∈ K, P i x)
    (Eventually.of_forall fun _ _ h => h.elim)
    (fun _ _ h he => he.mono fun _ h' _ hx => h' _ (h hx))
    (fun _ _ he he' => (he.and he').mono fun _ h' x hx => hx.elim (h'.1 x) (h'.2 x)) ?_
  intro x hx
  obtain ⟨pa,ha,pb,hb,hp⟩ := eventually_prod_iff.mp (h x hx)
  exact ⟨{y | pb y},hb,ha.mono fun _ hi _ hy => hp hi hy⟩

theorem compact_lt {ι X : Type} [TopologicalSpace X] {l : Filter ι} {J : Set X}
    {F G : ι → X → ℝ} {f g : X → ℝ} (hc : IsCompact J)
    (hf : ∀ x ∈ J, Tendsto (fun p => F p.1 p.2) (l ×ˢ 𝓝[J] x) (𝓝 (f x)))
    (hg : ∀ x ∈ J, Tendsto (fun p => G p.1 p.2) (l ×ˢ 𝓝[J] x) (𝓝 (g x)))
    (hl : ∀ x ∈ J, f x < g x) :
    ∀ᶠ i in l, ∀ x ∈ J, F i x < G i x :=
  compact_eventually hc fun x hx => (hf x hx).eventually_lt (hg x hx) (hl x hx)

theorem compact_min {f : ℝ → ℝ} (hy : y ≤ z) (hf : ContinuousOn f (Icc y z))
    (hp : ∀ x ∈ Icc y z, 0 < f x) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ Icc y z, k < f x := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hy) hf
  exact ⟨f x/2,half_pos (hp _ hx),fun t ht => (half_lt_self (hp _ hx)).trans_le (h ht)⟩

theorem compact_around {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 x, P t) :
    ∃ y z : ℝ, x ∈ Ioo y z ∧ ∀ t ∈ Icc y z, P t := by
  obtain ⟨l,r,⟨hl,hr⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨y,hy,hy'⟩ := exists_between hl
  obtain ⟨z,hz,hz'⟩ := exists_between hr
  exact ⟨y,z,⟨hy',hz⟩,fun _ ht => h (Icc_subset_Ioo hy hz' ht)⟩

theorem compact_rectangle {P : ℝ × ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (x,y), P t) :
    ∃ s t r z : ℝ, x ∈ Ioo s t ∧ y ∈ Ioo r z ∧
      ∀ p ∈ Icc s t ×ˢ Icc r z, P p := by
  rw [nhds_prod_eq,eventually_prod_iff] at hp
  obtain ⟨pa,ha,pb,hb,hp⟩ := hp
  obtain ⟨s,t,hx,h⟩ := compact_around ha
  obtain ⟨r,z,hy,g⟩ := compact_around hb
  exact ⟨s,t,r,z,hx,hy,fun p he => hp (h _ he.1) (g _ he.2)⟩

end BoundaryControl.Proof.Endpoint
