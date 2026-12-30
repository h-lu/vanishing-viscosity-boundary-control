module

public import Solution.EdgeFlat

/-! A contact at the terminal potential rules out positive one-sided slope there. -/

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


theorem phase_test (hy : y ∈ Icc 0 L) (he : V a y ≤ E) (hv : E ≤ V a L) :
    adjusted L a E ≤ 2*barrier L y (V a) E := by
  have hm : E ∈ Icc (m L a) (V a L) := ⟨(m_le B.ha.continuousOn hy).trans he,hv⟩
  have hl := (pairAction_le B.hL B.ha.continuousOn (z := (y,E)) ⟨⟨hy,hm⟩,he⟩).trans
    (G_le_star B.hL B.ha.continuousOn (low B) hm)
  simp only [pairAction] at hl
  unfold adjusted barrier
  linarith only [hl]

theorem barrier_small (hy : y ∈ Icc 0 L) :
    barrier L y (V a) (V a y) ≤ (L-y)*Real.sqrt (B.N*(L-y)) := by
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hy.2
    ((((cont_V B.ha.continuousOn).sub continuousOn_const).sqrt.mono
      (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)
    intervalIntegrable_const ?_
  intro x hx
  apply Real.sqrt_le_sqrt
  obtain ⟨t,ht,he⟩ := mvt (V_smooth B.ha) hy (Icc_subset_Icc_left hy.1 hx)
  rw [uIcc_of_le hx.1] at ht
  rw [he]
  exact mul_le_mul ((le_abs_self _).trans (B.V_bound t
    (Icc_subset_Icc hy.1 hx.2 ht))) (sub_le_sub_right hx.2 y) (sub_nonneg.mpr hx.1) B.npos.le

theorem slope_sign (hz : V a L ∈ Z L a) : D L (V a) L ≤ 0 := by
  by_contra! hp
  let k := D L (V a) L/2
  have hk : 0 < k := half_pos hp
  have hd := ((d_smooth B.hL (V_smooth B.ha)).continuousOn _
    (right_mem_Icc.mpr B.hL.le)).tendsto.eventually_const_le (half_lt_self hp)
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ),
      2*Real.sqrt (B.N*r) < (starTime L a-tauReal L a)*k :=
    (show Continuous (fun r => 2*Real.sqrt (B.N*r)) by fun_prop).continuousWithinAt.tendsto.eventually_lt_const
      (by simpa using mul_pos (slope_pos B) hk)
  obtain ⟨r,⟨hr,hv⟩,he,ht⟩ := ((segment B.hL 1 hd).and
    (hh.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin))).exists
  rw [one_mul] at hr hv
  have hy : L-r ∈ Icc 0 L := ⟨sub_nonneg.mpr hr,sub_le_self _ ht.le⟩
  obtain ⟨t,ht',ha⟩ := mvt (V_smooth B.ha) hy (right_mem_Icc.mpr B.hL.le)
  rw [uIcc_of_le hy.2] at ht'
  rw [sub_sub_cancel] at ha
  have hq : k*r ≤ V a L-V a (L-r) := ha.symm ▸ mul_le_mul_of_nonneg_right (hv t ht') ht.le
  have hl := sub_nonneg.mp ((mul_pos hk ht).le.trans hq)
  have hi := (phase_lower B hz (show 0 ≤ V a (L-r) from sq_nonneg _) hl).trans
    ((phase_test B hy le_rfl hl).trans (mul_le_mul_of_nonneg_left (barrier_small B hy)
      (by norm_num)))
  rw [sub_sub_cancel] at hi
  linarith only [hi,mul_lt_mul_of_pos_right he ht,mul_le_mul_of_nonneg_left hq (slope_pos B).le]

end BoundaryControl.Proof.Endpoint.Edge
