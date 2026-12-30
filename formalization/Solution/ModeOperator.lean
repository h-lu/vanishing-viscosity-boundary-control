module

public import Solution.ProfileProbe

/-! Rank-one maps from time to space on the true half-line L² spaces. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Response

open Spectrum Turning Short Edge Distribution HalfLine Rescale InnerProductSpace
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {z₀ z₁ : HalfLine.Space}
variable {b₀ : Level L a c h → ℝ} {u₀ : Modes L a c h}


abbrev Operator := HalfLine.Space →L[ℝ] HalfLine.Space

def test : Operator →L[ℝ] ℝ :=
  (innerSL ℝ probe).comp (ContinuousLinearMap.apply ℝ HalfLine.Space (kernel 1))

def target (L : ℝ) (a c : ℝ → ℝ) (E : ℝ) : Operator :=
  Amplitude.factor L a c E • rankOne ℝ (profile L a E) (kernel E)

def actual (B : Band L a c 0) (u : Moving L a c) : Operator :=
  Amplitude.value B u.h u.i.energy • rankOne ℝ (column u.i) (kernel u.i.energy)

theorem test_value (A : Operator) : test A = inner ℝ probe (A (kernel 1)) := rfl

theorem rank_limit {X : Type} {l : Filter X} {f g : X → HalfLine.Space}
    (hf : Tendsto f l (𝓝 z₀)) (hg : Tendsto g l (𝓝 z₁)) :
    Tendsto (fun i => rankOne ℝ (f i) (g i)) l (𝓝 (rankOne ℝ z₀ z₁)) := by
  have h := (((hf.sub_const z₀).norm.mul hg.norm).add
    (((hg.sub_const z₁).norm).const_mul ‖z₀‖))
  rw [sub_self,sub_self,norm_zero,zero_mul,mul_zero,add_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro i
  have he : rankOne ℝ (f i) (g i)-rankOne ℝ z₀ z₁ =
      rankOne ℝ (f i-z₀) (g i) + rankOne ℝ z₀ (g i-z₁) := by
    rw [map_sub,sub_apply,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [norm_rankOne,norm_rankOne])

variable (B : Band L a c 0)
include B


theorem target_pos (he : E ∈ core L a) : 0 < test (target L a c E) := by
  have hp := core_pos B he
  rw [test_value,target,smul_apply,rankOne_apply,real_inner_smul_right,
    real_inner_smul_right,gram hp one_pos]
  exact mul_pos (Amplitude.factor_pos B hp) (mul_pos (by positivity) (probe_pos B he))

theorem target_cont : ContinuousOn (target L a c) (core L a) := by
  intro E he
  have ht : Tendsto id (𝓝[core L a] E) (𝓝 E) := tendsto_id.mono_right nhdsWithin_le_nhds
  exact ((Amplitude.factor_cont B E he).tendsto).smul
    (rank_limit ((profile_cont B E he).tendsto) (kernel_limit (core_pos B he) ht))

theorem actual_limit (he : E ∈ core L a) :
    Tendsto (actual B) (Moving.near L a c E) (𝓝 (target L a c E)) :=
  (Amplitude.along_levels B he).smul
    (rank_limit (column_limit B he) (kernel_limit (core_pos B he) Moving.energy))

end BoundaryControl.Proof.Endpoint.Response
