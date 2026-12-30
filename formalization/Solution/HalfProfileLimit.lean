module

public import Solution.HalfProfile

/-! Strong convergence of the zero-extended, normalized, gauged right modes to their limiting profiles. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Rescale

open Spectrum Turning Short Edge Distribution HalfLine
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {v₁ v₂ q₁ q₂ u₁ u₂ : ℝ → ℝ}


def profile (L : ℝ) (a : ℝ → ℝ) (E : ℝ) := vector (model L a E)
def full (i : Level L a c h) := (Ioo 0 (L/h)).indicator (scaled i)
def column (i : Level L a c h) := vector (full i)

theorem full_mem (H : Medium L a c h) (i : Level L a c h) :
    MemLp (full i) 2 HalfLine.measure := by
  rw [full,memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,key_restrict]
  exact memLp_dx (scaled_cont H i)

theorem column_ae (H : Medium L a c h) (i : Level L a c h) :
    column i =ᵐ[HalfLine.measure] full i := vector_ae (full_mem H i)

variable (B : Band L a c 0)
include B


theorem model_mem (he : E ∈ core L a) : MemLp (model L a E) 2 HalfLine.measure := by
  obtain ⟨d,hd⟩ := gain_exists B
  refine ((exp_mem hd.1).const_mul B.pref).mono' (model_cont _ _ _).aestronglyMeasurable ?_
  filter_upwards [positive_ae] with x hx
  rw [Real.norm_eq_abs]
  exact model_decay B hd he.1 hx

theorem profile_ae (he : E ∈ core L a) :
    profile L a E =ᵐ[HalfLine.measure] model L a E := vector_ae (model_mem B he)

theorem profile_cont : ContinuousOn (profile L a) (core L a) := by
  intro E he
  obtain ⟨d,hd⟩ := gain_exists B
  have ht : Tendsto id (𝓝[core L a] E) (𝓝 E) := tendsto_id.mono_right nhdsWithin_le_nhds
  refine dominated (F := model L a) ((exp_mem hd.1).const_mul (2*B.pref)) (model_mem B he)
    (Eventually.mono self_mem_nhdsWithin (fun _ hx => model_mem B hx)) ?_
    (fun t ht' => model_limit L a ht' ht)
  filter_upwards [self_mem_nhdsWithin] with y hy t ht
  exact (abs_sub _ _).trans ((add_le_add (model_decay B hd hy.1 ht)
    (model_decay B hd he.1 ht)).trans_eq (by ring))

theorem full_decay (G : Gapped L a c h) (hd : Gain L a d) (he : m L a/2 ≤ i.energy)
    (t : ℝ) : |full i t| ≤ B.pref*Real.exp (-d*t) := by
  by_cases hx : t ∈ Ioo 0 (L/h)
  · rw [full,indicator_of_mem hx]
    exact scaled_decay B G hd he (Ioo_subset_Icc_self hx)
  rw [full,indicator_of_notMem hx,abs_zero]
  exact (mul_pos B.pref_pos (Real.exp_pos _)).le

theorem column_limit (he : E ∈ core L a) :
    Tendsto (fun u => column u.i) (Moving.near L a c E) (𝓝 (profile L a E)) := by
  obtain ⟨d,hd⟩ := gain_exists B
  refine dominated (l₀ := Moving.near L a c E) (F := fun u => full u.i) (g := model L a E) ((exp_mem hd.1).const_mul (2*B.pref))
    (model_mem B he) ((Moving.gap B).mono (fun _ h => full_mem h.some.H _)) ?_ ?_
  · filter_upwards [Moving.gap B,Moving.point.eventually self_mem_nhdsWithin] with u hg hu t ht
    exact (abs_sub _ _).trans ((add_le_add (full_decay B (i := u.i) hg.some hd hu.1 t)
      (model_decay B hd he.1 ht)).trans_eq (by ring))
  intro t ht
  refine (scaled_limit B (E := E) ht).congr' ?_
  filter_upwards [Moving.small.eventually (scale_room B.hL (t+1))] with u hu
  exact (indicator_of_mem (show t ∈ Ioo 0 (L/u.h) from ⟨ht,lt_of_lt_of_le (lt_add_one _) hu⟩)
    (scaled u.i)).symm

end BoundaryControl.Proof.Endpoint.Rescale
