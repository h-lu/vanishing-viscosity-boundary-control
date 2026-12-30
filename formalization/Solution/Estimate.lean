module

public import Solution.Edges

/-! Observation of general test functions by the interior residual and the left boundary derivative. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Carleman.Weight


variable {L T U h N : ℝ} {a b : ℝ → ℝ} {J : Jet} (W : Weight L T h)

theorem time_integral (hj : Regular L T J) (hU : U ∈ Ioo 0 T)
    (hb : ∀ z ∈ box L T, |J.u z| ≤ N ∧ |J.x z| ≤ N) :
    W.initial^2 * (∫ x, J.u (0,x)^2 ∂dx L) - L * W.tailError N U ≤
      ∫ z, W.timeDiv (W.weighted J) z ∂area L U := by
  have hw := W.weighted_regular hU.2 hj
  have hc := W.time_continuous hU.2 hw
  have h₁ : ContinuousOn (fun x => W.timeFlux (W.weighted J) (U,x) -
      W.timeFlux (W.weighted J) (0,x)) (Icc 0 L) :=
    (space_cont hc (right_mem_Icc.mpr hU.1.le)).sub (space_cont hc (left_mem_Icc.mpr hU.1.le))
  have h₂ : Integrable (fun x => W.initial^2 * J.u (0,x)^2) (dx L) :=
    integrable_dx (continuousOn_const.mul ((space_cont hj.u (left_mem_Icc.mpr W.hT.le)).pow 2))
  rw [ftc_time hU.1 hc (W.timeDiv_cont hU.2 hw) (fun _ ht _ hx => W.time_deriv hU.2 hw ht hx),
    ← integral_const_mul, ← int_const_dx W.hL.le, ← integral_sub h₂ (integrable_const _)]
  apply integral_mono_ae (h₂.sub (integrable_const _)) (integrable_dx h₁)
  filter_upwards [ae_Icc L] with x hx
  obtain ⟨hu, hv⟩ := hb (U,x) ⟨Ioo_subset_Icc_self hU, hx⟩
  simp only [Pi.sub_apply]
  linarith only [W.time_tail (Ioo_subset_Ico_self hU) hx hu hv, W.time_initial J hx]

theorem space_integral (hj : Regular L T J) (hU : U ∈ Ioo 0 T) :
    -(2 * (L+1) * ∫ t, observation h J t ^ 2 ∂dx T) ≤
      ∫ z, W.spaceDiv (W.weighted J) z ∂area L U := by
  have hw := W.weighted_regular hU.2 hj
  have hc := W.space_continuous hU.2 hw
  have h₁ : ContinuousOn (fun t => W.spaceFlux (W.weighted J) (t,L) -
      W.spaceFlux (W.weighted J) (t,0)) (Icc 0 U) :=
    (time_cont hc (right_mem_Icc.mpr W.hL.le)).sub (time_cont hc (left_mem_Icc.mpr W.hL.le))
  have h₂ : Integrable (fun t => observation h J t ^ 2) (dx T) :=
    integrable_dx ((hj.obs_cont W.hL).pow 2)
  have hL := W.hL
  rw [ftc_space hL hc (W.spaceDiv_cont hU.2 hw) (fun _ ht _ hx => W.space_deriv hw ht hx)]
  calc
    _ ≤ -(2 * (L+1) * ∫ t, observation h J t ^ 2 ∂dx U) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (integral_mono_measure (dx_mono hU.2.le)
        (Eventually.of_forall fun _ => sq_nonneg _) h₂) (by positivity))
    _ ≤ _ := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono_ae (((h₂.mono_measure (dx_mono hU.2.le)).const_mul _).neg)
        (integrable_dx h₁) ?_
      filter_upwards [ae_Icc U] with t ht
      exact W.space_estimate hj ⟨ht.1, ht.2.trans_lt hU.2⟩

theorem divergence_integral (hj : Regular L T J) (hU : U ∈ Ioo 0 T)
    (ha : ContinuousOn a (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L))
    (hc : ∀ x ∈ Icc 0 L, |a x| ≤ W.M ∧ |b x| ≤ W.M) :
    (∫ z, W.timeDiv (W.weighted J) z ∂area L U) +
      (∫ z, W.spaceDiv (W.weighted J) z ∂area L U) ≤
      2 * ∫ z, residual a b h J z ^ 2 ∂area L T := by
  have hw := W.weighted_regular hU.2 hj
  have ht := integrable_area (W.timeDiv_cont hU.2 hw)
  have hx := integrable_area (W.spaceDiv_cont hU.2 hw)
  have hi : Integrable (fun z => residual a b h J z ^ 2) (area L T) :=
    integrable_area ((hj.res_cont ha hb).pow 2)
  calc
    _ ≤ 2 * ∫ z, residual a b h J z ^ 2 ∂area L U := by
      rw [← integral_add ht hx, ← integral_const_mul]
      apply integral_mono_ae (ht.add hx) ((hi.mono_measure (area_mono hU.2.le)).const_mul _)
      filter_upwards [ae_box L U] with z hz
      exact W.div_bound hc J hz hU.2
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mono_measure (area_mono hU.2.le)
      (Eventually.of_forall fun _ => sq_nonneg _) hi) (by norm_num)

/-- Quantitative test inequality on the original unweighted rectangle. -/
theorem observation_estimate (hj : Regular L T J)
    (ha : ContinuousOn a (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L))
    (hc : ∀ x ∈ Icc 0 L, |a x| ≤ W.M ∧ |b x| ≤ W.M) :
    W.initial^2 * (∫ x, J.u (0,x)^2 ∂dx L) ≤
      2 * (∫ z, residual a b h J z ^ 2 ∂area L T) +
      2 * (L+1) * (∫ t, observation h J t ^ 2 ∂dx T) := by
  obtain ⟨A, hA⟩ := (box_compact L T).exists_bound_of_continuousOn hj.u
  obtain ⟨B, hB⟩ := (box_compact L T).exists_bound_of_continuousOn hj.x
  let N := max A B
  have hN (z) (hz : z ∈ box L T) : |J.u z| ≤ N ∧ |J.x z| ≤ N := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact ⟨(hA z hz).trans (le_max_left _ _), (hB z hz).trans (le_max_right _ _)⟩
  have hl := (tendsto_const_nhds (x := W.initial^2 * ∫ x, J.u (0,x)^2 ∂dx L)).sub
    ((W.tail_limit N).const_mul L)
  rw [mul_zero, sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT W.hT] with U hU
  linarith only [W.time_integral hj hU hN, W.space_integral hj hU,
    W.divergence_integral hj hU ha hb hc]

end BoundaryControl.Proof.Carleman.Weight
