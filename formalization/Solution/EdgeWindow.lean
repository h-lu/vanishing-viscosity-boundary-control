module

public import Solution.EdgeSlopeSign

/-! Scaled hypotheses at a quadratic endpoint, including quantitative room on both sides of the last turn. -/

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


structure Window (L y z E r k N : ℝ) (q : ℝ → ℝ) : Prop where
  size : 0 < r
  slope : 0 < k
  large : 1 ≤ N
  left : 0 ≤ y
  yz : y < z
  last : z < L
  length : L-y ≤ N*r
  fall : r^2/2 ≤ E-q y
  rise : ∀ x ∈ Icc z L, r^2/2 ≤ q x-E
  endBound : q L-E ≤ 2*r^2
  deriv : ∀ x ∈ Icc y z, k*r ≤ D L q x
  upper : ∀ x ∈ Icc y L, |D L q x| ≤ N*r
  second : ∀ x ∈ Icc y L, |D L (D L q) x| ≤ N

namespace Window

variable (U : Window L y z E r k N q) (hc : ContDiffOn ℝ ∞ q (Icc 0 L))

include U

theorem yz_sub : Icc y z ⊆ Icc 0 L := Icc_subset_Icc U.left U.last.le

theorem total : y < L := U.yz.trans U.last
theorem large_pos : 0 < N := zero_lt_one.trans_le U.large
theorem valid (hx : x ∈ Icc y L) : x ∈ Icc 0 L := Icc_subset_Icc_left U.left hx

include hc

theorem branch :
    ∃ b ∈ Ioo y z, q b = E ∧ r/(2*N) ≤ L-b ∧ r/(2*N) ≤ b-y := by
  have hp := U.size
  have hn := U.large_pos
  have hr := U.rise z (left_mem_Icc.mpr U.last.le)
  have ht : 0 < r^2/2 := by positivity
  have hy := sub_pos.mp (ht.trans_le U.fall)
  have hz := sub_pos.mp (ht.trans_le hr)
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc U.yz.le (hc.continuousOn.mono U.yz_sub)
    (show E ∈ Icc _ _ from ⟨hy.le,hz.le⟩)
  refine ⟨b,⟨lt_of_le_of_ne hb.1 (fun h => hy.ne (h.symm ▸ he)),
    lt_of_le_of_ne hb.2 (fun h => hz.ne (h ▸ he.symm))⟩,he,?_,?_⟩
  · obtain ⟨t,ht',hh⟩ := mvt hc (U.yz_sub hb) (U.yz_sub (right_mem_Icc.mpr U.yz.le))
    rw [uIcc_of_le hb.2] at ht'
    rw [he] at hh
    have hu := (le_abs_self _).trans (U.upper _ (Icc_subset_Icc hb.1 U.last.le ht'))
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hr,hh,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hb.2),
      mul_le_mul_of_nonneg_left U.last.le (mul_pos hn hp).le]
  obtain ⟨t,ht',hh⟩ := mvt hc (U.yz_sub (left_mem_Icc.mpr U.yz.le)) (U.yz_sub hb)
  rw [uIcc_of_le hb.1] at ht'
  rw [he] at hh
  have hu := (le_abs_self _).trans (U.upper _ (Icc_subset_Icc_right (hb.2.trans U.last.le) ht'))
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [U.fall,hh,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hb.1)]
end Window

end BoundaryControl.Proof.Endpoint.Edge
