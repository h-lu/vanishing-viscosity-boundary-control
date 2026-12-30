module

public import Solution.WindowRatio

/-! Convergence in operator norm of the full signed spectral windows, with the order of limits explicit. -/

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


variable (B : Band L a c 0)
include B


theorem remainder (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (G : Gapped L a c h) (S : Finset (Level L a c h)),
      ‖∑ i ∈ exterior S, summand G B S i‖ < ε := by
  obtain ⟨C,hC,hb⟩ := actual_bound B
  have ht : Tendsto (fun h : ℝ => h*C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (tendsto_id.mono_right (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const C
  filter_upwards [exterior_charge B one_pos,ht.eventually_lt_const he] with h hs hh G S
  have hf := mul_le_of_le_one_right G.hh.le (hs S)
  refine lt_of_le_of_lt ?_ ((mul_le_mul_of_nonneg_right hf hC).trans_lt hh)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [summand,norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Average.weighted_nonneg G.hh i)]
  refine (mul_le_of_le_one_left (mul_nonneg (Average.weighted_nonneg G.hh i) (norm_nonneg _)) (ratio_le G S i)).trans ?_
  exact mul_le_mul_of_nonneg_left (hb G i) (Average.weighted_nonneg G.hh i)

def Approaches (A : Operator) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ G : Gapped L a c h,
    ∀ᶠ R in atTop, dist (op G B (G.window R)) A < ε

theorem window_limit :
    ∃ A : Operator, Approaches B A ∧ (0 < ‖A‖ ↔ 0 < volume (Z L a)) := by
  obtain ⟨A,ht,hv⟩ := integral_limit B
  refine ⟨A,?_,hv⟩
  intro ε he
  have he' : 0 < ε/3 := by positivity
  filter_upwards [stages_iff.mp (Metric.tendsto_nhds.mp ht _ he'),remainder B he']
    with h hs hb G
  filter_upwards [G.cofinal.eventually hs,Metric.tendsto_nhds.mp (inner_diff G B) _ he']
    with R hu hi
  let S := G.window R
  let v := ∑ i ∈ inside S, summand G B S i
  let w := movingVector (actual B) S
  have h₁ : dist (op G B S) v < ε/3 := by
    rw [dist_eq_norm,op,← Distribution.split]
    exact (show ‖v + (∑ i ∈ exterior S, summand G B S i) - v‖ < ε/3 by
      rw [add_sub_cancel_left]; exact hb G S)
  have h₂ : dist v w < ε/3 := by
    rw [dist_zero_right] at hi
    rw [dist_eq_norm]
    exact hi
  have h₃ : dist w A < ε/3 := hu
  exact (dist_triangle (op G B S) v A).trans_lt
    (by linarith only [h₁,h₂,h₃,dist_triangle v w A])

end BoundaryControl.Proof.Endpoint.Response
