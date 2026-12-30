module

public import Solution.RootChange

/-! Joint limit of the correction integral and continuity of the predicted determinant prefactor. -/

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


def initial (L : ℝ) (a c : ℝ → ℝ) (E : ℝ) :=
  1/quarter L 0 a c E 0 * Real.exp (correction L 0 a c E)

def factor (L : ℝ) (a c : ℝ → ℝ) (E : ℝ) :=
  initial L a c E / (2*quarter L 0 a c E L)

variable (B : Band L a c 0)
include B


theorem correction_limit [l₀.IsCountablyGenerated] (he : 0 < E)
    (ha : Tendsto α l₀ (𝓝 0)) (hb : Tendsto β l₀ (𝓝 E)) :
    Tendsto (fun i => correction L (α i) a c (β i)) l₀ (𝓝 (correction L 0 a c E)) := by
  unfold correction
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => B.N / Band.κ L a 0) _ _ (integrable_const _)
  · filter_upwards [ae_Icc L] with x hx
    have hp := root_pos B.ha.continuousOn (B.shifted he.le) hx
    have ht := rootH_tendsto L a c x ha hb
    have hj := ((hb.const_add (V a x)).sqrt)
    unfold changeRate
    rw [rootH_zero]
    exact tendsto_const_nhds.div (ht.add hj) (add_pos hp hp).ne'
  · filter_upwards [hb.eventually_const_le he] with i hi
    exact (integrable_dx (change_cont B (α i) hi)).aestronglyMeasurable
  filter_upwards [hb.eventually_const_le he] with i hi
  filter_upwards [ae_Icc L] with x hx
  have hk := B.κ_le hi hx
  have hl : Band.κ L a 0 ≤ rootH L (α i) a c (β i) x + root a (β i) x :=
    hk.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [Real.norm_eq_abs,changeRate,abs_div,abs_of_pos (B.κ_pos.trans_le hl)]
  exact div_le_div₀ B.npos.le (B.W_bound _ hx) B.κ_pos hl

omit B in
theorem quarter_limit (x : ℝ) (ha : Tendsto α l₀ (𝓝 0)) (hb : Tendsto β l₀ (𝓝 E)) :
    Tendsto (fun i => quarter L (α i) a c (β i) x) l₀ (𝓝 (quarter L 0 a c E x)) := by
  unfold quarter
  rw [rootH_zero]
  exact (rootH_tendsto L a c x ha hb).sqrt

theorem factor_cont : ContinuousOn (factor L a c) (core L a) := by
  intro E he
  have h₁ := core_pos B he
  have ht : Tendsto id (𝓝[core L a] E) (𝓝 E) := tendsto_id.mono_right nhdsWithin_le_nhds
  have ha : Tendsto (fun _ => (0:ℝ)) (𝓝[core L a] E) (𝓝 0) := tendsto_const_nhds
  have h₀ := quarter_pos B h₁.le (left_mem_Icc.mpr B.hL.le)
  have hl := quarter_pos B h₁.le (right_mem_Icc.mpr B.hL.le)
  exact ((tendsto_const_nhds.div (quarter_limit (L := L) (a := a) (c := c) 0 ha ht) h₀.ne').mul
    (correction_limit B h₁ ha ht).rexp).div ((quarter_limit (L := L) (a := a) (c := c) L ha ht).const_mul 2)
      (mul_pos (by norm_num) hl).ne'

theorem factor_pos (he : 0 < E) : 0 < factor L a c E := by
  have := quarter_pos B he.le (left_mem_Icc.mpr B.hL.le)
  have := quarter_pos B he.le (right_mem_Icc.mpr B.hL.le)
  unfold factor initial
  positivity

end BoundaryControl.Proof.Endpoint.Amplitude
