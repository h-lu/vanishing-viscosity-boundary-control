module

public import Solution.EdgeAbsorb

/-! Quantitative potential bounds near a terminal stationary point with strictly negative curvature. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


variable (B : Band L a c 0)
include B


theorem coefficient_bounds :
    ∃ N : ℝ, 1 ≤ N ∧ B.N ≤ N ∧ ∀ x ∈ Icc 0 L,
      |D L (D L (V a)) x| ≤ N ∧ |D L (W L a c) x| ≤ N ∧
      ∀ h, 0 < h → h ≤ 1 → |D L (D L (Q L a c h)) x| ≤ N := by
  obtain ⟨K,_,hk⟩ := d_bound B.hL (V_smooth B.ha)
  obtain ⟨M,_,hm⟩ := q_bounds B
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (d_smooth B.hL (W_smooth B.hL B.ha B.hc)).continuousOn
  let N := max 1 (max B.N (max K (max A M)))
  refine ⟨N,le_max_left _ _,by unfold N; simp,fun x hx =>
    ⟨(hk x hx).trans ?_,(Real.norm_eq_abs _).symm.trans_le ((ha x hx).trans ?_),
      fun h hh ht => (hm h hh ht x hx).2.trans ?_⟩⟩ <;> unfold N <;> simp

theorem slope_bound (hd : D L (V a) L = 0)
    (hn : ∀ t ∈ Icc 0 L, |D L (D L (V a)) t| ≤ N) (hx : x ∈ Icc 0 L) :
    |D L (V a) x| ≤ N*(L-x) := by
  obtain ⟨t,ht,he⟩ := mvt (d_smooth B.hL (V_smooth B.ha)) hx (right_mem_Icc.mpr B.hL.le)
  rw [uIcc_of_le hx.2] at ht
  rw [hd,zero_sub] at he
  rw [← abs_neg,he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact mul_le_mul_of_nonneg_right (hn t (Icc_subset_Icc_left hx.1 ht)) (sub_nonneg.mpr hx.2)

theorem drop_bound (hd : D L (V a) L = 0)
    (hn : ∀ t ∈ Icc 0 L, |D L (D L (V a)) t| ≤ N) (hx : x ∈ Icc 0 L) :
    |V a L - V a x| ≤ N*(L-x)^2 := by
  have ht := taylor B.hL (V_smooth B.ha) (Subset.refl _) hn
    (right_mem_Icc.mpr B.hL.le) hx
  rw [hd,zero_mul,sub_zero,abs_sub_comm,sub_sq_comm] at ht
  exact ht

omit B in
theorem scales (hk : 0 < k) (N : ℝ) :
    ∃ C e : ℝ, 0 < e ∧ e < C ∧ k/2*C^2 ≥ 2 ∧ N*e^2 ≤ 1/4 := by
  let C := 1+Real.sqrt (4/k)
  have hc : 0 < C := by unfold C; positivity
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), N*e^2 ≤ 1/4 :=
    (show Continuous (fun e : ℝ => N*e^2) by fun_prop).continuousWithinAt.tendsto.eventually_le_const
      (by norm_num)
  obtain ⟨e,h₁,h₂,h₃⟩ := (he.and ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨C,e,h₂,h₃,?_,h₁⟩
  have h : 4/k ≤ C^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 4/k by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  rw [div_le_iff₀ hk] at h
  linarith

end BoundaryControl.Proof.Endpoint.Edge
