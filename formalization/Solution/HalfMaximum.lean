module

public import Solution.Descent

/-! Maximum principle with finite radii chosen separately for each finite spectral set. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


abbrev infinity : Filter ℂ := Filter.comap norm atTop

theorem norm_limit : Tendsto (fun z : ℂ => ‖z‖) infinity atTop := tendsto_comap

theorem far {p : ℂ → Prop} (he : ∀ᶠ z in infinity, p z) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → p z := by
  obtain ⟨s,hs,h⟩ := Filter.mem_comap.mp he
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hs
  exact ⟨R,fun z hz => h (hR ‖z‖ hz)⟩

theorem outside (S : Finset ι) (w : ι → ℝ) : ∀ᶠ z in infinity,
    (∀ i ∈ S, (w i:ℂ) ≠ z) ∧ (∀ i ∈ S, (w i:ℂ) ≠ -z) := by
  apply Eventually.and <;> apply (eventually_all_finset S).mpr <;> intro i _
  · filter_upwards [norm_limit.eventually (eventually_gt_atTop ‖(w i:ℂ)‖)] with z hz
    exact fun e => (ne_of_lt hz) (congrArg norm e)
  filter_upwards [norm_limit.eventually (eventually_gt_atTop ‖(w i:ℂ)‖)] with z hz
  exact fun e => (ne_of_lt hz) ((congrArg norm e).trans (norm_neg z))

theorem half_max {f : ℂ → ℂ} {g : ℂ → ℝ} {C : ℝ} (hg : Continuous g)
    (hf : ∀ z, g z ≤ 0 → DifferentiableAt ℂ f z) (hb : ∀ z, g z = 0 → ‖f z‖ ≤ C)
    (he : ∀ᶠ z in infinity, g z ≤ 0 → ‖f z‖ ≤ C) (hz : g z ≤ 0) : ‖f z‖ ≤ C := by
  obtain ⟨r,hr⟩ := far he
  let R := max ‖z‖ r
  let U := {u | g u ≤ 0}
  let V := {u : ℂ | ‖u‖ ≤ R}
  have hU : IsClosed U := isClosed_le hg continuous_const
  have hV : IsClosed V := isClosed_le continuous_norm continuous_const
  have hd : DifferentiableOn ℂ f (closure (U ∩ V)) := by
    rw [(hU.inter hV).closure_eq]
    exact fun u hu => (hf u hu.1).differentiableWithinAt
  have hm : Bornology.IsBounded (U ∩ V) := by
    apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := R)).subset
    exact fun u hu => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hu.2)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hm hd.diffContOnCl _
    (subset_closure (show z ∈ U ∩ V from ⟨hz,le_max_left ‖z‖ r⟩))
  intro u hu
  rcases frontier_inter_subset U V hu with h|h
  · exact hb u (frontier_le_subset_eq hg continuous_const h.1)
  have hx : ‖u‖ = R := frontier_le_subset_eq continuous_norm continuous_const h.2
  exact hr u ((le_max_right _ _).trans_eq hx.symm) (hU.closure_subset_iff.mpr (Subset.rfl) h.1)

theorem ratio_limit (v : ℂ) : Tendsto (fun z : ℂ => v/z) infinity (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_div]
  exact tendsto_const_nhds.div_atTop norm_limit

theorem partial_limit (u v : ℂ) : Tendsto (fun z : ℂ => u/(v-z)) infinity (𝓝 0) := by
  have ht := (ratio_limit u).div ((ratio_limit v).sub (tendsto_const_nhds (x := 1)))
    (by norm_num)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [norm_limit.eventually (eventually_gt_atTop 0)] with z hz
  have hn : z ≠ 0 := norm_pos_iff.mp hz
  rw [Pi.div_apply,← div_self hn,← sub_div,div_div_div_cancel_right₀ hn]

theorem rational_limit (S : Finset ι) (w b : ι → ℝ) (h : ℝ) :
    Tendsto (rational S w b h) infinity (𝓝 1) := by
  have ht := tendsto_finsetSum (f := fun i (z : ℂ) => (b i:ℂ)/((w i:ℂ)-z))
    S (fun i _ => partial_limit _ _)
  simpa only [Finset.sum_const_zero,mul_zero,add_zero] using! (ht.const_mul (h:ℂ)).const_add 1

theorem reciprocal_limit (S : Finset ι) (w : ι → ℝ) :
    Tendsto (fun z => ‖(blaschke S w z)⁻¹‖) infinity (𝓝 1) := by
  have ht (i : ι) (hi : i ∈ S) : Tendsto (fun z => ‖(ratio (w i) z)⁻¹‖) infinity (𝓝 1) := by
    have hu := ((partial_limit (2*w i) (w i)).sub (tendsto_const_nhds (x := 1))).norm
    rw [zero_sub,norm_neg,norm_one] at hu
    apply hu.congr'
    filter_upwards [(outside S w)] with z hz
    rw [ratio,inv_div]
    congr 1
    have he := sub_ne_zero.mpr (hz.1 i hi)
    field_simp
    ring
  simpa only [blaschke,← Finset.prod_inv_distrib,norm_prod,Finset.prod_const_one] using!
    tendsto_finsetProd S ht

end BoundaryControl.Proof.Short
