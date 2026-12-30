module

public import Solution.EdgeSegment

/-! The terminal barrier when the slope is negative or the first derivative vanishes with nonnegative curvature. -/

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


def Deep (L : ℝ) (a c : ℝ → ℝ) : Prop :=
  ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ {h : ℝ} (_G : Gapped L a c h) (i : Level L a c h),
      V a L-i.energy = r^2 → K*h ≤ r^2 → Endpoint.charge i ≤ M*r

variable (B : Band L a c 0)
include B


theorem flat_slope (hz : D L (V a) L < 0 ∨
    (D L (V a) L = 0 ∧ 0 ≤ D L (D L (V a)) L)) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[Icc 0 L] L, D L (V a) x ≤ ε*(L-x) := by
  have hj := right_mem_Icc.mpr B.hL.le
  have hc := d_smooth B.hL (V_smooth B.ha)
  rcases hz with hn|⟨hd,hk⟩
  · filter_upwards [(hc.continuousOn _ hj).tendsto.eventually_le_const hn,
      self_mem_nhdsWithin] with x hx hm
    exact hx.trans (mul_nonneg hε.le (sub_nonneg.mpr hm.2))
  have ht := ((d_smooth B.hL hc).continuousOn _ hj).tendsto.eventually_const_le
    ((neg_neg_of_pos hε).trans_le hk)
  obtain ⟨d,hd',he⟩ := Metric.mem_nhdsWithin_iff.mp ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds L hd'),self_mem_nhdsWithin] with x hx hm
  obtain ⟨t,ht,ha⟩ := mvt hc hm hj
  rw [uIcc_of_le hm.2] at ht
  have hh : -ε ≤ D L (D L (V a)) t := by
    apply he
    refine ⟨?_,Icc_subset_Icc_left hm.1 ht⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm.2)] at hx
    linarith [ht.1]
  rw [hd] at ha
  linarith only [ha,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hm.2)]

theorem flat_drop (hz : D L (V a) L < 0 ∨
    (D L (V a) L = 0 ∧ 0 ≤ D L (D L (V a)) L)) (hC : 0 < C) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), C*r ≤ L ∧
       ∀ x ∈ Icc (L-C*r) L, V a L-V a x ≤ r^2/2 := by
  let ε := 1/(2*C^2)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [segment B.hL C (flat_slope B hz hε),self_mem_nhdsWithin] with r hr (hp : 0 < r)
  refine ⟨hr.1,fun x hx => ?_⟩
  have hx' := Icc_subset_Icc_left (sub_nonneg.mpr hr.1) hx
  obtain ⟨t,ht,he⟩ := mvt (V_smooth B.ha) hx' (right_mem_Icc.mpr B.hL.le)
  rw [uIcc_of_le hx.2] at ht
  rw [he]
  have hl := (hr.2 t (Icc_subset_Icc_left hx.1 ht)).trans
    (mul_le_mul_of_nonneg_left (show L-t ≤ C*r by linarith [hx.1,ht.1]) hε.le)
  exact (mul_le_mul hl (show L-x ≤ C*r by linarith [hx.1]) (sub_nonneg.mpr hx.2)
    (by positivity)).trans_eq (by unfold ε; field_simp)

theorem deep_flat (hz : D L (V a) L < 0 ∨
    (D L (V a) L = 0 ∧ 0 ≤ D L (D L (V a)) L)) : Deep L a c := by
  have := time_pos B
  refine ⟨max 1 (4*B.N),1,le_max_left _ _,one_pos,?_⟩
  filter_upwards [flat_drop B hz (show 0 < starTime L a+2 by positivity),self_mem_nhdsWithin]
    with r hr (hp : 0 < r) h G i he hs
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left _ _) G.hh.le).trans hs
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right _ _) G.hh.le).trans hs
  rw [one_mul] at h₁ ⊢
  refine long_suppression G i hp he h₁ hr.1 ?_
  intro x hx
  have hq := (abs_le.mp (variation B G.hh (Icc_subset_Icc_left (sub_nonneg.mpr hr.1) hx))).1
  linarith only [hq,hr.2 x hx,he,h₂]

end BoundaryControl.Proof.Endpoint.Edge
