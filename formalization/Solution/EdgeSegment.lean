module

public import Solution.LongBarrier

/-! One-sided differential tests on a shrinking right segment. -/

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


theorem segment (hL : 0 < L) (C : ℝ) {P : ℝ → Prop}
    (hp : ∀ᶠ x in 𝓝[Icc 0 L] L, P x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), C*r ≤ L ∧ ∀ x ∈ Icc (L-C*r) L, P x := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hp
  have ht : Tendsto (fun r => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using! (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).const_mul C
  filter_upwards [ht.eventually_le_const hL,ht.eventually_lt_const hε] with r hr ht'
  refine ⟨hr,fun x hx => he ⟨?_,(sub_nonneg.mpr hr).trans hx.1,hx.2⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  linarith [hx.1]

theorem lower_slope (hL : 0 < L) (hu : ContDiffOn ℝ ∞ u (Icc 0 L))
    (hz : D L u L = 0) (hx : x ∈ Icc 0 L)
    (hb : ∀ t ∈ Icc x L, D L (D L u) t ≤ -k) :
    k*(L-x) ≤ D L u x := by
  obtain ⟨t,ht,he⟩ := mvt (d_smooth hL hu) hx (right_mem_Icc.mpr hL.le)
  rw [uIcc_of_le hx.2] at ht
  rw [hz] at he
  linarith only [he,mul_le_mul_of_nonneg_right (hb t ht) (sub_nonneg.mpr hx.2)]

theorem lower_drop (hu : ContDiffOn ℝ ∞ u (Icc 0 L))
    (hx : x ∈ Icc 0 L) (hb : ∀ t ∈ Icc x L, k*(L-t) ≤ D L u t) :
    k/2*(L-x)^2 ≤ u L-u x := by
  let F t := u t + k/2*(L-t)^2
  have hc : ContinuousOn F (Icc x L) := (hu.continuousOn.mono
    (Icc_subset_Icc_left hx.1)).add (by fun_prop)
  have hd (t) (ht : t ∈ Ioo x L) : HasDerivAt F (D L u t - k*(L-t)) t := by
    convert (d_at hu (Ioo_subset_Ioo_left hx.1 ht)).add
      ((((hasDerivAt_id' t).const_sub L).pow 2).const_mul (k/2)) using 1
    simp
    ring
  have hm : MonotoneOn F (Icc x L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    exact sub_nonneg.mpr (hb _ (Ioo_subset_Icc_self ht))
  have ht := hm (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2
  simp only [F,sub_self] at ht
  linarith

end BoundaryControl.Proof.Endpoint.Edge
