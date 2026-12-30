module

public import Solution.Eigenmodes

/-! Density of finite observed mode packets in the range of the shifted inverse. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Dirichlet

variable {L h σ : ℝ} {a c : ℝ → ℝ} {W : Potential L}

theorem sol_zero (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    solution (0 : Data L) x = 0 := by simpa using solution_mul hL 0 0 hx

def packets (W : Potential L) (a c : ℝ → ℝ) (h : ℝ) : Submodule ℝ (Data L) where
  carrier := {f | ∃ u : Modes L a c h,
    EqOn (u.state 0) (fun x => gauge a h x * solution (W.pre f) x) (Icc 0 L)}
  add_mem' := by
    rintro f g ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u.append v, fun x hx => ?_⟩
    rw [Modes.state_append,hu hx,hv hx,map_add]
    dsimp only
    rw [solution_add W.hL _ _ hx,mul_add]
  smul_mem' := by
    rintro s f ⟨u,hu⟩
    refine ⟨u.scale s, fun x hx => ?_⟩
    rw [Modes.state_scale,hu hx,map_smul]
    dsimp only
    rw [solution_mul W.hL _ _ hx,mul_left_comm]
  zero_mem' := by
    refine ⟨⟨0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j⟩,fun x hx => ?_⟩
    simp [Modes.state,adjoint,sol_zero W.hL hx]

theorem packets_dense (hs : Shift W a c h σ) : Dense (packets W a c h : Set (Data L)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply le_bot_iff.mp
  rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot W.compact W.symmetric]
  apply Submodule.orthogonal_le
  refine iSup_le fun μ f hf => ?_
  have he : W.R f = μ • f := Module.End.mem_eigenspace_iff.mp hf
  by_cases hμ : μ = 0
  · rw [hμ,zero_smul] at he
    rw [W.injective (he.trans (map_zero _).symm)]
    exact Submodule.zero_mem _
  · let u : Modes L a c h := ⟨1, fun _ => h^2 * μ⁻¹ - σ, fun _ => solution (W.pre f),
      fun _ => Potential.eigen_mode hs hμ he⟩
    exact ⟨u, fun x _ => by simp [u,Modes.state,adjoint,gauge]⟩

theorem approx_range (hs : Shift W a c h σ) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (f : Data L) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Modes L a c h, ∀ x ∈ Icc 0 L,
      |u.state 0 x - gauge a h x * solution (W.pre f) x| ≤ x * ε := by
  have hL := W.hL
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (gauge_smooth hL ha h).continuousOn
  have hn : 0 ≤ N := (norm_nonneg _).trans (hN 0 (left_mem_Icc.mpr hL.le))
  let C := N * (2 * (‖W.pre‖ * Real.sqrt L))
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨g,hg,hfg⟩ := (packets_dense hs).exists_dist_lt f
    (show 0 < ε / (C+1) by positivity)
  obtain ⟨u,hu⟩ := hg
  rw [dist_comm,dist_eq_norm,lt_div_iff₀ (by positivity : 0 < C+1)] at hfg
  have hm : N * (2 * (‖W.pre (g-f)‖ * Real.sqrt L)) ≤ ε := by
    calc
      _ ≤ N * (2 * (‖W.pre‖ * ‖g-f‖ * Real.sqrt L)) := by
        gcongr
        exact W.pre.le_opNorm _
      _ = ‖g-f‖ * C := by unfold C; ring
      _ ≤ ε := by linarith [norm_nonneg (g-f)]
  refine ⟨u, fun x hx => ?_⟩
  have hdiff : solution (W.pre (g-f)) x =
      solution (W.pre g) x - solution (W.pre f) x := by
    rw [map_sub,sub_eq_add_neg (W.pre g),← neg_one_smul ℝ (W.pre f),
      solution_add hL _ _ hx, solution_mul hL _ _ hx]
    ring
  rw [hu hx,← mul_sub,← hdiff,abs_mul,← Real.norm_eq_abs (gauge a h x)]
  calc
    _ ≤ N * (x * (2 * (‖W.pre (g-f)‖ * Real.sqrt L))) :=
      mul_le_mul (hN x hx) (solution_bound hL _ hx) (abs_nonneg _) hn
    _ = x * (N * (2 * (‖W.pre (g-f)‖ * Real.sqrt L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hx.1

end BoundaryControl.Proof.Dirichlet
