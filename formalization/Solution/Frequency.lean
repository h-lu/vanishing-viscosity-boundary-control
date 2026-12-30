module

public import Solution.RateSlope

/-! Choosing the auxiliary frequency and duration with an arbitrarily small loss on the exponential scale. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


theorem linear_cont {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → |f y-f x| ≤ M*(y-x)) :
    ContinuousOn f (Ici 0) := by
  apply LipschitzOnWith.continuousOn (K := ⟨M,hM⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist _ _ ≤ M*dist x y
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf x y hx h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact hf y x hy h

theorem span_cont (B : Band L a c 0) : ContinuousOn (spanLimit L a c) (Ici 0) := by
  have hp := B.gap_pos
  have ht := trace_nonneg L a 0
  apply linear_cont (M := 2*trace L a 0/Band.gap L a 0) (by positivity)
  intro x y hx hy
  obtain ⟨hu,hv⟩ := span_compare B hx hy
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
  apply (sub_le_iff_le_add'.mpr hv).trans_eq
  ring

theorem span_high (B : Band L a c 0) (hr : 0 < R) :
    spanLimit L a c R ≤ 4*trace L a R := by
  apply le_of_tendsto_of_tendsto (span_limit B R) ((weight_limit B hr.le).const_mul 4)
  filter_upwards [staged B] with x hx
  simp only [span,spanTime,Function.comp_apply,weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := hx.some.positive i
  have hh := hx.some.hh
  have hr' := hp.trans_le (le_radius R i.energy)
  rw [← mul_div_assoc,← mul_div_assoc,mul_comm 4,div_le_div_iff₀ hr' (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (le_radius R i.energy) hh.le,
    mul_le_mul_of_nonneg_left (shift_le_radius R i.energy) hh.le]

theorem high_frequency (B : Band L a c 0) (ht : 0 < T) :
    ∃ R : ℝ, 0 < R ∧ spanLimit L a c R < T/2 := by
  have hL := B.hL
  let r := 8*L/T
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r^2,by positivity,(span_high B (sq_pos_of_pos hr)).trans_lt ?_⟩
  apply (mul_le_mul_of_nonneg_left (trace_high B.hL B.ha.continuousOn
    (sq_pos_of_pos hr)) (by norm_num : (0:ℝ) ≤ 4)).trans_lt
  rw [Real.sqrt_sq hr.le]
  unfold r
  field_simp
  linarith

theorem choose_span (B : Band L a c 0) (hT : 0 < T)
    (hv : 0 ≤ v) (hl : T ≤ spanLimit L a c v) (hε : 0 < ε) :
    ∃ Ω : ℝ, v < Ω ∧ T/2 < spanLimit L a c Ω ∧ spanLimit L a c Ω < T ∧
      (T-spanLimit L a c Ω)*Ω < ε := by
  obtain ⟨R,hR,hu⟩ := high_frequency B hT
  have hr : v < R := by
    by_contra! h
    linarith [(span_compare B hR.le h).1]
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (half_pos hT) (div_pos hε hR))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
  have hc := (span_cont B).mono (show Icc v R ⊆ Ici 0 from fun y hy => hv.trans hy.1)
  obtain ⟨Ω,hΩ,h⟩ := intermediate_value_Icc' hr.le hc
    (show T-δ ∈ Icc _ _ from ⟨by linarith,by linarith⟩)
  refine ⟨Ω,hΩ.1.lt_of_ne (fun he => by rw [← he] at h; linarith),by linarith,by linarith,?_⟩
  rw [h,sub_sub_cancel]
  exact (mul_le_mul_of_nonneg_left hΩ.2 hδ.le).trans_lt ((lt_div_iff₀ hR).mp h₂)

end BoundaryControl.Proof.Short
