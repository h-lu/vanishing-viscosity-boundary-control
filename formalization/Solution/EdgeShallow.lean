module

public import Solution.EdgePhase

/-! Control of the critical weights for all levels at most a fixed multiple of h below the edge. -/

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


theorem variation (hh : 0 < h) (hx : x ∈ Icc 0 L) :
    |Q L a c h x-V a x| ≤ h*B.N := by
  rw [Q,add_sub_cancel_left,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (B.W_bound x hx) hh.le

theorem edge_variation (hh : 0 < h) (hx : x ∈ Icc 0 L) :
    |Q L a c h x-V a L| ≤ h*B.N + B.N*(L-x) := by
  refine (abs_sub_le _ (V a x) _).trans (add_le_add (variation B hh hx) ?_)
  obtain ⟨t,ht,he⟩ := mvt (V_smooth B.ha) hx (right_mem_Icc.mpr B.hL.le)
  rw [uIcc_of_le hx.2] at ht
  rw [abs_sub_comm,he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact mul_le_mul_of_nonneg_right (B.V_bound _ (Icc_subset_Icc_left hx.1 ht))
    (sub_nonneg.mpr hx.2)

theorem unweighted (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h),
      (∀ i ∈ S, |i.energy-V a L| ≤ r^2) → (∑ i ∈ S, h*i.rightFlux^2) ≤ 20*r^3 := by
  have hn : ∀ᶠ h in 𝓝[>] (0:ℝ), h*B.N + B.N*(h/r) ≤ r^2 :=
    (show Continuous (fun h => h*B.N + B.N*(h/r)) by fun_prop).continuousWithinAt.tendsto.eventually_le_const
      (by simp; positivity)
  filter_upwards [hn,Ioc_mem_nhdsGT (mul_pos B.hL hr)] with h hv hh S hs
  have hy : L-h/r ∈ Icc 0 L := ⟨sub_nonneg.mpr ((div_le_iff₀ hr).mpr hh.2),
    sub_le_self _ (div_nonneg hh.1.le hr.le)⟩
  refine cubic (B.medium hh.1) hy hr (by rw [sub_sub_cancel,mul_div_cancel₀ _ hr.ne']) ?_ hs
  intro x hx
  refine (edge_variation B hh.1 (Icc_subset_Icc_left hy.1 hx)).trans (le_trans ?_ hv)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hx.1]) B.npos.le)

theorem shallow (hr : 0 < r) (hK : 0 ≤ K) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h),
      (∀ i ∈ S, |i.energy-V a L| ≤ r^2) → (∀ i ∈ S, V a L-i.energy ≤ K*h) →
      (∑ i ∈ S, Endpoint.weighted i) ≤ Real.exp (starTime L a*K)*(20*r^3) := by
  filter_upwards [unweighted B hr,self_mem_nhdsWithin] with h hu (hh : 0 < h) S hs hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu S hs) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i ht => weighted_near B hh hK (hi i ht)

end BoundaryControl.Proof.Endpoint.Edge
