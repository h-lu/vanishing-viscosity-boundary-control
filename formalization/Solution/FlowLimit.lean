module

public import Solution.FlowError

/-! Pointwise convergence of positions for the unit Dirichlet data on a fixed scaled interval. -/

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


theorem difference_limit {q u w : ι → ℝ → ℝ}
    (ht : 0 < t)
    (hs : ∀ᶠ i in l₀, Flow t 1 (q i) (u i) (w i) ∧ u i 0 = 0 ∧ w i 0 = 1)
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l₀, ∀ x ∈ Icc 0 t, |q i x-k| ≤ ε) :
    Tendsto (fun i => u i t) l₀ (𝓝 (sine k t)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((sine_cont k).continuousOn (s := Icc 0 t))
  have hn : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr ht.le))
  let M := 1+|k|
  have hm : 0 < M := by unfold M; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl : ∀ᶠ δ in 𝓝[>] (0:ℝ), (δ*C)^2*Real.exp (t*(M+2)) < ε^2 :=
    (show Continuous (fun δ : ℝ => (δ*C)^2*Real.exp (t*(M+2))) by
      fun_prop).continuousWithinAt.tendsto.eventually_lt_const (by simp; positivity)
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and hl).exists
  filter_upwards [hs,hq 1 one_pos,hq δ hδ] with i hi hb hu
  have ha (x) (hx : x ∈ Icc 0 t) : |q i x| ≤ M := by
    rw [← sub_add_cancel (q i x) k]
    exact (abs_add_le _ _).trans (add_le_add (hb _ hx) le_rfl)
  have hd (x) (hx : x ∈ Icc 0 t) : |(q i x-k)*sine k x| ≤ δ*C := by
    rw [abs_mul]
    exact mul_le_mul (hu _ hx) ((Real.norm_eq_abs _).symm.trans_le (hC x hx)) (abs_nonneg _) hδ.le
  have hj := difference ht hi.1 (wave_flow t k) (hi.2.1.trans (sine_zero k).symm)
    (hi.2.2.trans (cosine_zero k).symm) hm.le ha hd
  rw [Real.dist_eq,abs_lt]
  exact abs_lt_of_sq_lt_sq' (hj.trans_lt h) he.le

end BoundaryControl.Proof.Endpoint.Rescale
