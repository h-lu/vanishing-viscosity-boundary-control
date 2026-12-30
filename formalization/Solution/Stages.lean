module

public import Solution.LiftProbe

/-! Cofinal finite sets at each viscosity, followed by the positive vanishing-viscosity limit. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


theorem converge_close {α : Type} {l : Filter α} [NeBot l] {f : α → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∀ᶠ x in l, |f x-r| ≤ ε) :
    ∃ r : ℝ, Tendsto f l (𝓝 r) := by
  rw [← cauchy_map_iff_exists_tendsto,Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨r,hr⟩ := hf (ε/3) (by positivity)
  refine ⟨{x : ℝ | |x-r| ≤ ε/3},hr,?_⟩
  intro x hx y hy
  change |x-r| ≤ ε/3 at hx
  change |y-r| ≤ ε/3 at hy
  rw [Real.dist_eq,abs_lt]
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  constructor <;> linarith

structure Stage (L : ℝ) (a c : ℝ → ℝ) where
  h : ℝ
  set : Finset (Level L a c h)

def stages (L : ℝ) (a c : ℝ → ℝ) : Filter (Stage L a c) where
  sets := {U | ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ S : Finset (Level L a c h) in atTop, ⟨h,S⟩ ∈ U}
  univ_sets := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => mem_univ _
  sets_of_superset := by
    intro U V hU hUV
    simp only [Set.mem_ofPred_eq] at hU ⊢
    exact Eventually.mono hU fun _ h => h.mono fun _ hu => hUV hu
  inter_sets := by
    intro U V hU hV
    simp only [Set.mem_ofPred_eq] at hU hV ⊢
    exact Eventually.mono (Eventually.and hU hV) fun _ h => h.1.and h.2

theorem stages_iff {P : Stage L a c → Prop} :
    (∀ᶠ x in stages L a c, P x) ↔
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ S : Finset (Level L a c h) in atTop, P ⟨h,S⟩ := Iff.rfl

instance (L : ℝ) (a c : ℝ → ℝ) : NeBot (stages L a c) := by
  rw [← Filter.frequently_true_iff_neBot]
  intro hf
  obtain ⟨h,hf⟩ := (stages_iff.mp hf).exists
  obtain ⟨S,hf⟩ := hf.exists
  exact hf trivial

theorem stage_h : Tendsto (Stage.h (L := L) (a := a) (c := c)) (stages L a c) (𝓝[>] 0) := by
  apply tendsto_def.mpr
  intro U hu
  exact stages_iff.mpr (Eventually.mono hu fun _ h => Eventually.of_forall fun _ => h)

theorem staged (B : Band L a c 0) :
    ∀ᶠ x in stages L a c, Nonempty (Gapped L a c x.h) :=
  stage_h.eventually (gapped_eventually B)

theorem weight_limit (B : Band L a c 0) (hr : 0 ≤ r) :
    Tendsto (fun x : Stage L a c => weight x.set r) (stages L a c) (𝓝 (trace L a r)) := by
  have hx : Tendsto (Stage.h (L := L) (a := a) (c := c)) (stages L a c) (𝓝 0) :=
    stage_h.mono_right nhdsWithin_le_nhds
  have hu := ((hx.mul_const B.C).const_add 1).mul_const (trace L a r)
  have hl := (tendsto_const_nhds (x := trace L a r)).sub (hx.mul_const B.A)
  simp only [zero_mul,add_zero,one_mul,sub_zero] at hu hl
  have hv : ∀ᶠ x : Stage L a c in stages L a c,
      trace L a r - x.h*B.A ≤ weight x.set r ∧
      weight x.set r ≤ (1+x.h*B.C)*trace L a r := by
    rw [stages_iff]
    filter_upwards [B.weight_estimates] with h hh
    exact (hh r hr).2.mono fun S hs => ⟨hs,(hh r hr).1 S⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hv.mono fun _ h => h.1)
    (hv.mono fun _ h => h.2)

end BoundaryControl.Proof.Short
