module

public import Solution.WaveCompare

/-! Cofinal finite sums in the exact real eigenbasis. Only the two one-sided Parseval identities are needed. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}

namespace Parameters

variable (H : Parameters L y s k r K a c)
include H


theorem sum_estimate (B : Band L a c 0) (hh : 0 < h) (he : 0 < η)
    (hd : 0 < d) (hs : d ≤ 1) (S : Finset (Level L a c h)) :
    |(∑ i ∈ S, contribution y (shift L h y η k) k s η i) -
      η/h * ∑ i ∈ S, ‖coefficient y i (osc L h y η k r)‖^2| ≤
    d*(η/h) * (∫ x in y..L, ‖osc L h y η k r x‖^2) +
      (2/d)/(h*η) * (∫ x in y..L, ‖err L h y η k r s (Q L a c h) x‖^2) := by
  have J := B.medium hh
  have hy := Ioo_subset_Icc_self H.cut
  have ht := H.test B hh η
  have h₁ := ((parseval J hy ht.fc).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq
    (parseval J hy ht.fc).tsum_eq
  have h₂ := ((parseval J hy ht.rc).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq
    (parseval J hy ht.rc).tsum_eq
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hx := compare hh he hd hs (wronskian J hy i ht)
  rw [jump_norm] at hx
  exact hx

theorem normalization (hh : 0 < h) (he : 0 < η) :
    |η/h*(∫ x in y..L, ‖osc L h y η k r x‖^2)-k| ≤ 2*h/η*K^3 := by
  have hk := H.freq
  have hy := H.cut
  have hi := H.inv
  have hK := H.pos
  have h₁ := wave_energy hy.2 (div_pos (mul_pos hh hk) he)
  simp_rw [osc_norm _ _ _ _ hh he hk]
  rw [show ∀ x : ℝ, η/h*x-k = η/h*(x-h*k/η) from fun x => by field_simp,
    abs_mul,abs_of_pos (div_pos he hh)]
  refine (mul_le_mul_of_nonneg_left h₁ (div_pos he hh).le).trans ?_
  have h₃ := mul_le_mul (pow_le_pow_left₀ hk.le H.kMax 2) hi
    (by have := sub_pos.mpr hy.2; positivity) (sq_nonneg _)
  convert mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*h/η) using 1
  · field_simp
  · ring

theorem small_error (B : Band L a c 0) (hd : 0 < d) (hs : d ≤ 1) :
    (2/d)/(d^5*d^3) * (∫ x in y..L, ‖err L (d^5) y (d^3) k r s (Q L a c (d^5)) x‖^2) ≤
      2*d*noise K := by
  apply (mul_le_mul_of_nonneg_left (H.residual_integral B hd hs)
    (by positivity : 0 ≤ (2/d)/(d^5*d^3))).trans_eq
  field_simp

end Parameters

end BoundaryControl.Proof.Endpoint.Wave
