module

public import Solution.EdgeTest

/-! A cubic flux bound in a quadratic energy window, by the exact real Parseval identity. -/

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


theorem bessel (H : Medium L a c h) (hy : y ∈ Icc 0 L)
    (hc : ContinuousOn f (Icc 0 L)) (hb : ∀ x ∈ Icc y L, |f x| ≤ K)
    (S : Finset (Level L a c h)) :
    (∑ i ∈ S, projection y i f ^2) ≤ (L-y)*K^2 := by
  have hp := parseval_real H hy hc
  refine ((hp.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq hp.tsum_eq).trans ?_
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on hy.2
    (((hc.pow 2).mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)
    intervalIntegrable_const
  intro x hx
  simpa only [sq_abs,Pi.pow_apply] using pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2

theorem cap_bound (hh : 0 < h) (hr : 0 < r) (he : r*(L-y) = h) (hx : x ∈ Icc y L) :
    |cap h y r x| ≤ 1 := by
  have hn := sub_nonneg.mpr hx.1
  have ht := (div_le_one hh).mpr ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 y)
    hr.le).trans_eq he)
  rw [cap,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (by positivity) ht

theorem cubic (H : Medium L a c h) (hy : y ∈ Icc 0 L)
    (hr : 0 < r) (he : r*(L-y) = h) (hq : ∀ x ∈ Icc y L, |Q L a c h x-v| ≤ r^2)
    (hs : ∀ i ∈ S, |i.energy-v| ≤ r^2) :
    (∑ i ∈ S, h*i.rightFlux^2) ≤ 20*r^3 := by
  let F := cap h y r
  let G := residual h y r v (Q L a c h)
  have hf (x) (hx : x ∈ Icc y L) : |F x| ≤ 1 := cap_bound H.hh hr he hx
  have hg (x) (hx : x ∈ Icc y L) : |G x| ≤ 3*r^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*r^2 by positivity)]
    linarith only [mul_le_mul (hq x hx) (hf x hx) (abs_nonneg _) (sq_nonneg r)]
  have h₁ := bessel H hy (cap_cont _ _ _).continuousOn hf S
  have h₂ := bessel H hy (residual_cont H _ _ _) hg S
  apply le_of_mul_le_mul_left _ H.hh
  calc
    _ ≤ ∑ i ∈ S, (2*projection y i G^2+2*r^4*projection y i F^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [show h*(h*i.rightFlux^2) = (h*i.rightFlux)^2 by ring,flux_test H hy he i v]
      have hm := pow_le_pow_left₀ (abs_nonneg _) (hs i hi) 2
      rw [sq_abs] at hm
      change (projection y i G-(i.energy-v)*projection y i F)^2 ≤ _
      linarith only [sq_nonneg (projection y i G+(i.energy-v)*projection y i F),
        mul_le_mul_of_nonneg_right hm (sq_nonneg (projection y i F))]
    _ ≤ 2*((L-y)*(3*r^2)^2)+2*r^4*((L-y)*1^2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
    _ = _ := by rw [← he]; ring

end BoundaryControl.Proof.Endpoint.Edge
