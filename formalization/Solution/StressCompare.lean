module

public import Solution.StressEnvelope

/-! Uniform comparison of the smoothed stress with the jump of the outgoing wave. -/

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


def localTerm (J : Patch L a c) (s η : ℝ) (i : Level L a c h) :=
  h*poisson η (i.energy-s)*stress J.l J.r J.y i

def smoothed (J : Patch L a c) (S : Finset (Level L a c h)) (s : ℝ) :=
  ∑ i ∈ S, localTerm J s (width h) i

theorem localSize_pos (B : Band L a c 0) (hk : 0 < K) : 0 < localSize B.N K := by
  have := B.npos
  unfold localSize
  positivity

variable {C : ℝ} {J : Patch L a c} (H : Parameters L J.y s k r K a c)
  (B : Band L a c 0)

include H B in
theorem local_error (hh : 0 < h) (he : 0 < η) (hd : h+η ≤ δ) (hs : δ*K ≤ 1)
    (hz : J.l+δ ≤ s) (ht : s+δ ≤ J.r) (G : Gapped L a c h) (hC : 0 < C)
    (i : Level L a c h)
    (hb : ∀ k ρ : ℝ, 0 ≤ k → k ≤ K → |ρ| ≤ 1 →
        |stress J.l J.r J.y i-intensity J.y ρ k i| ≤ C*i.energy*(1+i.φ J.y^2)) :
    |localTerm J s η i - contribution J.y (shift L h J.y η k) k s η i| ≤
      δ*localSize B.N K*contribution J.y (shift L h J.y η k) k s η i +
        η*(1+J.r/δ)^2*C*reserve J.y i := by
  have hp := (add_pos hh he).trans_le hd
  have hx := H.shift_bound hh he
  have hρ := hx.2.trans ((mul_le_mul_of_nonneg_right ((add_comm η h).trans_le hd) H.pos.le).trans hs)
  have hg := mul_pos hh (poisson_pos he (i.energy-s))
  rw [localTerm,contribution,← mul_sub,abs_mul,abs_of_pos hg]
  rcases le_total |i.energy-s| δ with h|h
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (reserve_nonneg G _ _))
    have hi : i.energy ∈ Icc J.l J.r := by
      rw [abs_le] at h
      constructor <;> linarith [h.1,h.2]
    rw [stress,ite_eq_left hi,mul_left_comm (δ*_)]
    exact mul_le_mul_of_nonneg_left (H.near B hh he h hd hs) hg.le
  have hr := J.pos B (right_mem_Icc.mpr (sub_pos.mp J.gap).le)
  apply le_add_of_nonneg_of_le
    (mul_nonneg (mul_pos hp (localSize_pos B H.pos)).le
      (mul_nonneg hg.le (intensity_nonneg _ _ _ _)))
  apply poisson_far hh he hp (G.positive i) (s := s) (by linarith) hr.le h
    (hb k _ H.freq.le H.kMax (by rwa [abs_of_pos hx.1]))

include H B in
theorem compare_sum (hh : 0 < h) (hd : h+width h ≤ δ) (hs : δ*K ≤ 1)
    (hz : J.l+δ ≤ s) (ht : s+δ ≤ J.r) (G : Gapped L a c h) (hC : 0 < C)
    (hb : ∀ i : Level L a c h, ∀ k ρ : ℝ, 0 ≤ k → k ≤ K → |ρ| ≤ 1 →
      |stress J.l J.r J.y i-intensity J.y ρ k i| ≤ C*i.energy*(1+i.φ J.y^2))
    (hn : (∑ i ∈ S, reserve J.y i) ≤ N)
    (ha : |(∑ i ∈ S, contribution J.y (shift L h J.y (width h) k) k s (width h) i)-k| ≤ ε) :
    |smoothed J S s-k| ≤ δ*localSize B.N K*(K+ε) + width h*(1+J.r/δ)^2*C*N + ε := by
  have he := width_pos hh
  apply (abs_sub_le _ _ _).trans
  apply add_le_add _ ha
  rw [smoothed,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ => local_error H B hh he hd hs hz ht G hC i (hb i)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp ha).2,H.kMax])
    (mul_pos ((add_pos hh he).trans_le hd) (localSize_pos B H.pos)).le)
    (mul_le_mul_of_nonneg_left hn (by positivity))

end BoundaryControl.Proof.Endpoint.Wave
