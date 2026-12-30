module

public import Solution.WindowNorm

/-! Recovering observation coefficients from a unit-scale reflected packet. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Response

open Spectrum Turning Short Edge Distribution HalfLine Rescale InnerProductSpace
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {z₀ z₁ : HalfLine.Space}
variable {b₀ : Level L a c h → ℝ} {u₀ : Modes L a c h}


def input (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) :=
  reflectPacket S Level.energy 1 b

def coefficient (S : Finset (Level L a c h)) (z : HalfLine.Space) (i : Level L a c h) :=
  h*Spectrum.multiplier S i*inner ℝ (kernel i.energy) z

def project (S : Finset (Level L a c h)) (z : HalfLine.Space) := input S (coefficient S z)

variable (G : Gapped L a c h)
include G

theorem packet_scale (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) :
    ‖packet S Level.energy h b‖^2 = h*‖input S b‖^2 := by
  rw [input,reflect_norm S G.positive (energy_injective _ _ _ _) one_pos]
  simp only [← real_inner_self_eq_norm_sq,packet,sum_inner,real_inner_smul_left,inner_sum,
    real_inner_smul_right,gram_scaled G.positive G.hh,gram_scaled G.positive one_pos,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

theorem recover (b : Level L a c h → ℝ) (hi : i ∈ S) :
    coefficient S (input S b) i = b i := by
  rw [coefficient,real_inner_comm,input,reflectPacket,sum_inner,
    Finset.sum_eq_single_of_mem i hi]
  · have hp := G.pivot_nonzero S i
    have he := G.positive i
    have hh := G.hh
    have ht := reversed_inner G.positive (energy_injective _ _ _ _) one_pos hi i
    simp only [div_one] at ht
    rw [real_inner_smul_left,ht,← show pivot S Level.energy i =
      product (S.erase i) Level.energy i.energy from rfl,Spectrum.multiplier]
    field_simp
    ring
  intro j hj hne
  have hz : product (S.erase j) Level.energy i.energy = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,hi⟩) (by simp [HalfLine.factor])
  have ht := reversed_inner G.positive (energy_injective _ _ _ _) one_pos hj i
  simp only [div_one] at ht
  rw [real_inner_smul_left,ht,hz,zero_div,mul_zero,mul_zero]

theorem projection_moment (z : HalfLine.Space) (hi : i ∈ S) :
    inner ℝ (kernel i.energy) (project S z) = inner ℝ (kernel i.energy) z := by
  have hh := G.hh
  have he := G.positive i
  have hp := G.pivot_nonzero S i
  have hn : h*Spectrum.multiplier S i ≠ 0 := by unfold Spectrum.multiplier; positivity
  exact mul_left_cancel₀ hn (recover G (coefficient S z) hi)

theorem projection_norm (S : Finset (Level L a c h)) (z : HalfLine.Space) :
    ‖project S z‖ ≤ ‖z‖ := by
  have hx : inner ℝ (project S z) (project S z-z) = 0 := by
    change inner ℝ (reflectPacket S Level.energy 1 (coefficient S z)) _ = 0
    rw [reflectPacket,sum_inner]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [real_inner_smul_left,reversed,packet,sum_inner]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [div_one,real_inner_smul_left,inner_sub_right,projection_moment G z hj,sub_self,mul_zero]
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at hx
  rcases (norm_nonneg (project S z)).eq_or_lt with h|h
  · rw [← h]; exact norm_nonneg _
  exact le_of_mul_le_mul_left (by rw [← sq,hx]; exact real_inner_le_norm _ _) h

end BoundaryControl.Proof.Endpoint.Response
