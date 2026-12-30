module

public import Solution.StressCompare

/-! Smoothed local stress converges uniformly on every strictly interior energy interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}


theorem smoothed_same (J : Patch L a c) (s : ℝ) {U : Finset (Level L a c h)}
    (hu : U ⊆ S) (he : ∀ i : Level L a c h, i.energy ∈ Icc J.l J.r → i ∈ U) :
    smoothed J S s = smoothed J U s := by
  symm
  apply Finset.sum_subset hu
  intro i _ hi
  have hn : i.energy ∉ Icc J.l J.r := fun h => hi (he _ h)
  simp only [localTerm,stress,hn,ite_false,mul_zero]

theorem uniform_stress (B : Band L a c 0) (J : Patch L a c)
    {l u : ℝ} (hl : J.l < l) (hu : u < J.r) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ S : Finset (Level L a c h) in atTop,
      ∀ t ∈ Icc l u, |smoothed J S t-number a J.y t| ≤ ε := by
  obtain ⟨K,hK,hp⟩ := parameters B J
  obtain ⟨C,hC,hc⟩ := trace_envelope B J K
  obtain ⟨N,hN,hn⟩ := reserve_bound B (Ioo_subset_Icc_self J.y_mem)
  have hx : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*localSize B.N K*K < ε :=
    ((continuous_id.mul continuous_const).mul continuous_const).continuousWithinAt.tendsto.eventually_lt_const
      (by simpa)
  have hj : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*K < 1 :=
    (continuous_id.mul continuous_const).continuousWithinAt.tendsto.eventually_lt_const (by simp)
  obtain ⟨δ,⟨hd,h₁⟩,⟨_,h₂⟩,h₃,h₄⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ),
    d ∈ Ioc 0 (l-J.l) from Ioc_mem_nhdsGT (sub_pos.mpr hl)).and
    ((show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc 0 (J.r-u) from Ioc_mem_nhdsGT
      (sub_pos.mpr hu)).and (hx.and hj))).exists
  have hz := (((error_zero K).const_add K).const_mul (δ*localSize B.N K)).add
    ((((width_zero.mul_const ((1+J.r/δ)^2)).mul_const C).mul_const N))
  have hlim := hz.add (error_zero K)
  simp only [zero_mul,add_zero] at hlim
  have hs : Tendsto (fun h => h+width h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id,zero_add] using! (tendsto_id.mono_right nhdsWithin_le_nhds).add width_zero
  filter_upwards [gapped_eventually B,hc,hn,hs.eventually_le_const hd,
    step_zero.eventually_le_const zero_lt_one,hlim.eventually_le_const h₃] with h hg hb hn hs ht hm
  obtain ⟨G⟩ := hg
  filter_upwards [eventually_ge_atTop (G.window (J.r+1))] with S hS s hmem
  have H := hp s ⟨hl.le.trans hmem.1,hmem.2.trans hu.le⟩
  obtain ⟨U,hU,ha⟩ := ((eventually_ge_atTop S).and (H.cofinal B G.hh ht)).exists
  have hi (i : Level L a c h) (he : i.energy ∈ Icc J.l J.r) : i ∈ S :=
    hS (G.mem_window.mpr (he.2.trans_lt (lt_add_one _)))
  rw [← smoothed_same J s hU hi]
  exact (compare_sum H B G.hh hs h₄.le (by linarith [hmem.1]) (by linarith [hmem.2]) G hC hb
    (hn U) ha).trans hm

end BoundaryControl.Proof.Endpoint.Wave
