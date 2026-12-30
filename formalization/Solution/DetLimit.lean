module

public import Solution.DetBound

/-! Exact limit of the determinant after removing the leading real action. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Amplitude

open Spectrum Turning Short Edge Distribution
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}


variable (B : Band L a c 0)
include B


theorem growth_limit [l₀.IsCountablyGenerated] (he : 0 < E)
    (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : Tendsto β l₀ (𝓝 E)) :
    Tendsto (fun i => growth B (α i) (β i)) l₀ (𝓝 (initial L a c E)) := by
  obtain ⟨M,hm⟩ := slow_band B
  have hh := ha.mono_right nhdsWithin_le_nhds
  have ht := quarter_limit (L := L) (a := a) (c := c) 0 hh hb
  have hp := quarter_pos B he.le (left_mem_Icc.mpr B.hL.le)
  have hx := ((tendsto_const_nhds (x := (1:ℝ))).div ht hp.ne').mul (correction_limit B he hh hb).rexp
  have hd := hh.const_mul (4*M^2+16*M^3*L)
  rw [mul_zero] at hd
  refine Ratio.squeeze ?_ hd hx
  filter_upwards [ha.eventually hm,hb.eventually_const_le he] with i hi hh
  exact growth_ratio B (hi _ hh) hh

theorem value_limit [l₀.IsCountablyGenerated] (he : 0 < E)
    (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : Tendsto β l₀ (𝓝 E)) :
    Tendsto (fun i => value B (α i) (β i)) l₀ (𝓝 (factor L a c E)) := by
  have hh := ha.mono_right nhdsWithin_le_nhds
  have ht := quarter_limit (L := L) (a := a) (c := c) L hh hb
  have hp := quarter_pos B he.le (right_mem_Icc.mpr B.hL.le)
  have hs := (mismatch_zero B ha (hb.eventually_const_le he)).div ht hp.ne'
  have hl := ((growth_limit B he ha hb).sub hs).div (ht.const_mul 2) (mul_pos (by norm_num) hp).ne'
  rw [zero_div,sub_zero] at hl
  refine hl.congr' ?_
  obtain ⟨M,hm⟩ := slow_band B
  filter_upwards [ha.eventually hm,hb.eventually_const_le he] with i hi hh
  have H := hi (β i) hh
  exact (value_identity B H.hh (H.pos _ (right_mem_Icc.mpr B.hL.le))).symm

theorem along_levels (he : E ∈ core L a) :
    Tendsto (fun u => value B u.h u.i.energy) (Moving.near L a c E) (𝓝 (factor L a c E)) :=
  value_limit B (core_pos B he) Moving.small Moving.energy

end BoundaryControl.Proof.Endpoint.Amplitude
