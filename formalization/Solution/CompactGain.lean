module

public import Solution.ShortRate

/-! Uniform convergence for energies chosen after the viscosity and the finite spectral window. -/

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


theorem gain_dist {f : ℝ → ℝ} (_ht : 0 < T)
    (hf : ∀ r s : ℝ, 0 ≤ r → r ≤ s →
      f r-T*(s-r) ≤ f s ∧ f s ≤ f r-T*(s-r)/2) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |f r-f s| ≤ T*|r-s| := by
  have aux (r s : ℝ) (hr : 0 ≤ r) (hx : r ≤ s) :
      |f r-f s| ≤ T*|r-s| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_le]
    have h := hf _ _ hr hx
    constructor <;> linarith [mul_nonneg _ht.le (sub_nonneg.mpr hx)]
  rcases le_total r s with h|h
  · exact aux r s hr h
  rw [abs_sub_comm,abs_sub_comm r]
  exact aux s r hs h

theorem compact_eventually {α : Type} {l : Filter α} {K : Set ℝ} {P : α → ℝ → Prop}
    (hK : IsCompact K) (hp : ∀ y ∈ K, ∀ᶠ z : α × ℝ in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  simp only [← eventually_iSup, ← hK.prod_nhdsSet_eq_biSup] at hp
  exact hp.curry.mono fun _ h => h.self_of_nhdsSet

namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem gain_cont (B : Band L a c 0) :
    ContinuousOn (gainLimit L a c T Ω) (Ici 0) := by
  apply LipschitzOnWith.continuousOn (K := ⟨T,J.ht.le⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  exact gain_dist J.ht (fun _ _ => J.gain_inc B) hx hy

theorem uniform (B : Band L a c 0) (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in stages L a c, ∀ E ∈ Icc 0 R, |gain x.set T Ω E-gainLimit L a c T Ω E| ≤ ε := by
  suffices H : ∀ᶠ x in stages L a c, ∀ E ∈ Icc 0 R, 0 ≤ E →
      |gain x.set T Ω E-gainLimit L a c T Ω E| ≤ ε from
    H.mono fun _ hx _ he => hx _ he he.1
  apply compact_eventually isCompact_Icc
  intro y hy
  have ht : Tendsto (fun z : Stage L a c × ℝ =>
      2*(T*|z.2-y|) + |gain z.1.set T Ω y-gainLimit L a c T Ω y|)
      (stages L a c ×ˢ 𝓝 y) (𝓝 0) := by
    have hh : Tendsto (fun z : Stage L a c × ℝ => z.2) (stages L a c ×ˢ 𝓝 y)
        (𝓝 y) := tendsto_snd
    have hu := (gain_limit B T Ω y).comp
      (tendsto_fst (g := 𝓝 y) (f := stages L a c))
    simpa using ((((hh.sub_const y).abs.const_mul T).const_mul 2).add
      (hu.sub_const (gainLimit L a c T Ω y)).abs)
  filter_upwards [ht.eventually_le_const hε,tendsto_fst.eventually (staged B),
    tendsto_fst.eventually (J.span_le B)] with z hz hg hs
  intro h
  have h₁ := gain_dist J.ht (fun _ _ => gain_increment hg.some J.ht hs) h hy.1
  have h₂ := gain_dist J.ht (fun _ _ => J.gain_inc B) h hy.1
  rw [abs_le] at h₁ h₂ ⊢
  have h₃ := abs_le.mp (show |gain z.1.set T Ω y-gainLimit L a c T Ω y| ≤ ε - 2*(T*|z.2-y|) by linarith)
  constructor <;> linarith
end Timing

end BoundaryControl.Proof.Short
