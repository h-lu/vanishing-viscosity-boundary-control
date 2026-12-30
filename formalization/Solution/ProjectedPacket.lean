module

public import Solution.CriticalQuotient

/-! Exact projection onto a dilated exponential family written as an actual reflected packet. -/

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

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}

variable {f : ℂ → ℂ} {modes : Modes L a c h}


namespace Scaling
variable (D : Scaling L a c)


def rate (h : ℝ) (i : Level L a c h) := i.energy / D.vertex h

def coefficient (S : Finset (Level L a c h)) (g : HalfLine.Space) (i : Level L a c h) :=
  (2*i.energy)/(D.vertex h * pivot S Level.energy i) * inner ℝ g (kernel (D.rate h i))

def project (p : Stage L a c) (g : HalfLine.Space) := D.input p.set (D.coefficient p.set g)

theorem rate_inj (hh : 0 < h) : Function.Injective (D.rate h) :=
  fun _ _ h => energy_injective _ _ _ _ ((div_left_inj₀ (D.vp hh).ne').mp h)

theorem orthogonal (H : Gapped L a c h) (g : HalfLine.Space) {i : Level L a c h} (hi : i ∈ S) :
    inner ℝ (g-D.project ⟨h,S⟩ g) (kernel (D.rate h i)) = 0 := by
  change inner ℝ (g-reflectPacket S Level.energy (D.vertex h) (D.coefficient S g))
    (kernel (D.rate h i)) = 0
  rw [inner_sub_left,reflectPacket,sum_inner,Finset.sum_eq_single_of_mem i hi]
  · have hp := H.pivot_nonzero S i
    have he := H.positive i
    have hv := D.vp H.hh
    rw [real_inner_smul_left,coefficient,rate,reversed_inner H.positive (energy_injective _ _ _ _)
      hv hi,← show pivot S Level.energy i = product (S.erase i) Level.energy i.energy from rfl]
    field_simp
    ring
  intro j hj hne
  have hz : product (S.erase j) Level.energy i.energy = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,hi⟩) (by simp [factor])
  rw [real_inner_smul_left,rate,reversed_inner H.positive (energy_injective _ _ _ _)
    (D.vp H.hh) hj,hz,zero_div,mul_zero,mul_zero]

theorem residual_gram (H : Gapped L a c h) (S : Finset (Level L a c h)) (g : HalfLine.Space) :
    ‖g-D.project ⟨h,S⟩ g‖^2 = inner ℝ (g-D.project ⟨h,S⟩ g) g := by
  let w := g-D.project ⟨h,S⟩ g
  have he : inner ℝ w (D.project ⟨h,S⟩ g) = 0 := by
    change inner ℝ w (reflectPacket S Level.energy (D.vertex h) (D.coefficient S g)) = 0
    rw [reflectPacket,inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [real_inner_smul_right,reversed,packet,inner_sum]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [real_inner_smul_right]
    exact mul_eq_zero_of_right _ (D.orthogonal H g hj)
  rw [← real_inner_self_eq_norm_sq,inner_sub_right,he,sub_zero]

theorem projection_error (H : Gapped L a c h) (S : Finset (Level L a c h))
    {n : ℕ} {v b : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    (hg : (∑ i, b i • kernel (v i)) = g) :
    ‖D.project ⟨h,S⟩ g - g‖ ≤ ‖∑ i, b i • (product S (D.rate h) (v i) • kernel (v i))‖ := by
  rw [norm_sub_rev]
  have he := projection_bound S (fun i => div_pos (H.positive i) (D.vp H.hh))
    (D.rate_inj H.hh) (g-D.project ⟨h,S⟩ g) (fun _ hi => D.orthogonal H g hi)
    Finset.univ v b (fun i _ => hv i)
  rw [hg,← D.residual_gram H S g,abs_of_nonneg (sq_nonneg _),sq] at he
  rcases (norm_nonneg (g-D.project ⟨h,S⟩ g)).eq_or_lt with h|h
  · rw [← h]; exact norm_nonneg _
  exact le_of_mul_le_mul_left he h

end Scaling

end BoundaryControl.Proof.Critical
