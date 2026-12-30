module

public import Solution.PoissonShift

/-! Uniformly small errors on bounded energies pass to viscosity weighted spectral sums. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Average

open Spectrum Turning Short Wave
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {J : Patch L a c} {f g : ℝ → ℝ}


theorem scaled_zero {ι : Type} {l : Filter ι} {g : ι → ℝ} (M : ℝ)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |g i| ≤ ε*M) :
    Tendsto g l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*M < δ :=
    (continuous_id.mul continuous_const).continuousWithinAt.tendsto.eventually_lt_const (by simpa)
  obtain ⟨ε,he,h⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and ht).exists
  filter_upwards [hg ε he] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi.trans_lt h

theorem sum_zero (B : Band L a c 0) (R K : ℝ) (hK : 0 < K)
    (F : ∀ {h : ℝ}, Level L a c h → ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h,
      (i.energy ≤ R → |F i| ≤ ε*K) ∧ (R < i.energy → F i = 0)) :
    Tendsto (fun p : Stage L a c => ∑ i ∈ p.set, p.h*F i) (stages L a c) (𝓝 0) := by
  apply scaled_zero (K*|R| *B.traceBudget)
  intro ε hε
  rw [stages_iff]
  filter_upwards [hf ε hε,B.eventually_gap,Ioc_mem_nhdsGT zero_lt_one] with h hi hb hh
  refine Eventually.of_forall fun S => ?_
  let G : Gapped L a c h := ⟨B,hh.1,hb⟩
  change |∑ i ∈ S, h*F i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.trace_budget hh.2 S) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp := G.positive i
  have ha := hh.1
  rcases le_or_gt i.energy R with h₁ | h₁
  · rw [abs_mul,abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left ((hi i).1 h₁) ha.le).trans ?_
    rw [← mul_div_assoc,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (h₁.trans (le_abs_self R)) (by positivity :
      0 ≤ h*(ε*K))).trans_eq (by ring)
  rw [(hi i).2 h₁,mul_zero,abs_zero]
  positivity

end BoundaryControl.Proof.Endpoint.Average
