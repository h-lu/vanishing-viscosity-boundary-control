module

public import Solution.Block

/-! The rank-one Gram defect of a single factor and the induced estimate for its divided difference. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine.Tilt

variable {ι κ : Type} {A : Finset ι} {r b : ι → ℝ} {S : Finset κ} {w : κ → ℝ}
variable {u v a d s t h : ℝ} {F G : ℝ → ℝ}


private theorem gram_step (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    x * (y * (1/(s+t))) =
      x*factor a s * (y*factor a t * (1/(s+t))) + 2*a*(x/(a+s)*(y/(a+t))) := by
  unfold factor
  field_simp
  ring

theorem gram_defect (A : Finset ι) (r b : ι → ℝ)
    (hr : ∀ i ∈ A, 0 < r i) (ha : 0 < a) :
    ‖synth A r b‖^2 = ‖synth A r (scaled r b (factor a))‖^2 +
      2*a*(∑ i ∈ A, b i/(a+r i))^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,sq]
  simp only [synth,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [gram (hr j hj) (hr i hi),add_comm (r j) (r i),mul_comm (b j / _) (b i / _)]
  exact gram_step ha (hr i hi) (hr j hj) _ _

private theorem divided_eq (A : Finset ι) (r b : ι → ℝ) (hr : ∀ i ∈ A, 0 < r i)
    (ha : 0 < a) (hv : 0 < v) (hu : u = 0 ∨ ∀ i ∈ A, r i ≠ v) :
    u * divided A r b (factor a) v = u * ((-2*a)/(a+v) * ∑ i ∈ A, b i/(a+r i)) := by
  rcases hu with rfl|hu
  · simp
  congr 1
  rw [divided,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := hr i hi
  have := sub_ne_zero.mpr (hu i hi)
  unfold factor
  field_simp
  ring

theorem factor_contractive (ha : 0 < a) : Contractive (factor a) := by
  intro ι A r b hr v hv u hu
  rw [gram_defect A r b hr ha,mul_assoc 2 u,divided_eq A r b hr ha hv hu]
  let z := ∑ i ∈ A, b i/(a+r i)
  have he : u^2/(2*v) - (u*factor a v)^2/(2*v) = 2*a*(u/(a+v))^2 := by
    unfold factor
    field_simp
    ring
  have hs := mul_nonneg (show 0 ≤ 2*a by positivity) (sq_nonneg (z+u/(a+v)))
  unfold z at hs
  simp only [div_eq_mul_inv] at hs he ⊢
  linarith only [he,hs]

end BoundaryControl.Proof.HalfLine.Tilt
