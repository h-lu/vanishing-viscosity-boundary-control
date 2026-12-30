module

public import Solution.Subcritical

/-! The cubic coefficient at transit time is strictly positive, by a second difference of resolvents. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}


def third (S : Finset (Level L a c h)) := ∑ i ∈ S, h/i.energy^3

theorem third_bound (G : Gapped L a c h) (S : Finset (Level L a c h)) :
    weight S 0 - 2 * weight S 1 + weight S 2 ≤ 2 * third S := by
  simp only [weight,third,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := G.positive i
  have hh := G.hh
  rw [add_zero,show h/i.energy - 2*(h/(i.energy+1)) + h/(i.energy+2) =
    2*h/(i.energy*(i.energy+1)*(i.energy+2)) by field_simp; ring,← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ,sq]
  gcongr <;> linarith

theorem third_pos (B : Band L a c 0)
    (hu : Tendsto (fun p : Stage L a c => third p.set) (stages L a c) (𝓝 v)) : 0 < v := by
  have hw := ((weight_limit B (r := 0) le_rfl).sub
    ((weight_limit B zero_le_one).const_mul 2)).add (weight_limit B (r := 2) (by norm_num))
  have hb := le_of_tendsto_of_tendsto hw (hu.const_mul 2)
    ((staged B).mono fun p hp => third_bound hp.some p.set)
  obtain ⟨R,hR,hx⟩ := exists_p_bound B.ha.continuousOn
  have he := correction_lower B.hL B.ha.continuousOn B.m_pos zero_le_one hx
  have hp := B.hL
  rw [correction_eq B.ha.continuousOn B.m_pos zero_le_one,mul_one] at he
  linarith only [hb,show 0 < (trace L a 0-2*trace L a 1+trace L a 2)/3 from
    lt_of_lt_of_le (by positivity) he]

structure Scaling (L : ℝ) (a c : ℝ → ℝ) where
  B : Band L a c 0
  A : ℝ
  pos : 0 < A
  cubic : Tendsto (fun p : Stage L a c => third p.set) (stages L a c) (𝓝 (3*A/8))

theorem scaling_exists (B : Band L a c 0) : Nonempty (Scaling L a c) := by
  obtain ⟨u,hu⟩ := moment_all B 2 0 le_rfl
  have ht : Tendsto (fun p : Stage L a c => third p.set) (stages L a c) (𝓝 u) := by
    apply hu.congr'
    filter_upwards [staged B] with p hp
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := hp.some.positive i
    rw [moment,zero_mul,add_zero,div_one]
    field_simp
  have h₁ := third_pos B ht
  exact ⟨⟨B,8*u/3,by positivity,by rwa [show 3*(8*u/3)/8 = u by ring]⟩⟩

end BoundaryControl.Proof.Critical
