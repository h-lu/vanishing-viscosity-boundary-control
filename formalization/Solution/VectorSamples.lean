module

public import Solution.CorePartition

/-! Approximation of the vector integral on the spectral core by a finite combination of scalar tests. -/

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


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F G : ℝ → X}


def vector (F : ℝ → X) (S : Finset (Level L a c h)) :=
  ∑ i ∈ inside S, Endpoint.weighted i • F i.energy

theorem vector_error (hh : 0 < h) (he : 0 ≤ ε) (S : Finset (Level L a c h))
    (hfg : ∀ x ∈ core L a, ‖F x-G x‖ ≤ ε) :
    ‖vector F S - vector G S‖ ≤ (∑ i ∈ S, Endpoint.weighted i) * ε := by
  rw [vector,vector,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (show inside S ⊆ S from Finset.filter_subset _ _) (fun i _ _ => weighted_nonneg hh i)) he)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg hh i)]
  exact mul_le_mul_of_nonneg_left (hfg _ (Finset.mem_filter.mp hi).2) (weighted_nonneg hh i)

theorem approximation_point {D : Finset ℝ} {b : ℝ → ℝ → ℝ} (F : ℝ → X)
    (hp : ∀ x ∈ D, 0 ≤ b x y) (hs : ∑ x ∈ D, b x y = 1)
    (hc : ∀ x ∈ D, b x y ≠ 0 → ‖F x-F y‖ ≤ ε) :
    ‖F y-∑ x ∈ D, b x y • F x‖ ≤ ε := by
  have he : ∑ x ∈ D, b x y • (F y-F x) = F y-∑ x ∈ D, b x y • F x := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ D, b x y * ε := by
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases hz : b x y = 0
      · simp [hz]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp x hx),norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hc x hx hz) (hp x hx)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem vector_finite (D : Finset ℝ) (b : ℝ → ℝ → ℝ) (F : ℝ → X)
    (S : Finset (Level L a c h)) :
    vector (fun y => ∑ x ∈ D, b x y • F x) S =
      ∑ x ∈ D, sampled (b x) (inside S) • F x := by
  simp only [vector,sampled,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

end BoundaryControl.Proof.Endpoint.Distribution
