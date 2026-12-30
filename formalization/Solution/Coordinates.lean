module

public import Solution.Multiplier

/-! The coefficient in an actual mode packet is controlled by the two boundary traces, with all small spectral gaps eliminated. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


open HalfLine
open scoped Classical

variable {b : Level L a c h → ℝ} {u : Modes L a c h} {t : ℝ}

theorem Groups.state_real (g : Groups u S b) (H : Medium L a c h) (hx : x ∈ Icc 0 L)
    (t : ℝ) : u.state t x =
      ∑ i ∈ S, b i / i.flux * Real.exp (-i.energy*t/h) * (gauge a h x * i.φ x) := by
  apply Complex.ofReal_injective
  rw [g.state_eq H t hx,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Contour.damp_real,H.level_eq i hx,
    ← mul_div_assoc,gauge]
  have := Complex.ofReal_ne_zero.mpr (i.flux_ne H)
  field_simp

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


include G

theorem reflect_component (hi : i ∈ S) (b : Level L a c h → ℝ) :
    b i = multiplier S i * inner ℝ (reflectPacket S Level.energy h b) (kernel i.rate) := by
  have hp := G.positive i
  have hh := G.hh
  have hn := G.pivot_nonzero S i
  rw [reflectPacket,sum_inner,Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left,Level.rate,reversed_inner G.positive (energy_injective _ _ _ _) hh hi,
      ← show pivot S Level.energy i = product (S.erase i) Level.energy i.energy from rfl,
      multiplier]
    field_simp
    ring
  · intro j hj hne
    have hz : product (S.erase j) Level.energy i.energy = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,hi⟩) (by simp [factor])
    rw [real_inner_smul_left,Level.rate,reversed_inner G.positive (energy_injective _ _ _ _) hh hj,
      hz,zero_div,mul_zero,mul_zero]

theorem kernel_eq (i : Level L a c h) : ‖kernel i.rate‖^2 = h/(2*i.energy) := by
  rw [Level.rate,kernel_norm_sq (div_pos (G.positive i) G.hh),← mul_div_assoc,one_div,inv_div]

theorem coeff_bound (hi : i ∈ S) (b : Level L a c h → ℝ) :
    |b i / i.flux| ≤ ‖G.H.det (-↑i.energy)‖ * |i.rightFlux| *
      (‖packet S Level.energy h b‖ * ‖kernel i.rate‖) := by
  rw [G.reflect_component hi b,abs_div,abs_mul]
  apply (div_le_iff₀ (abs_pos.mpr (i.flux_ne G.H))).mpr
  apply (mul_le_mul (G.abs_multiplier_le S i) (abs_real_inner_le_norm _ _)
    (abs_nonneg _) (by positivity)).trans_eq
  rw [reflect_norm S G.positive (energy_injective _ _ _ _) G.hh]
  ring

theorem reversed_coefficient (S : Finset (Level L a c h)) (j i : Level L a c h) :
    entry S Level.energy j i = multiplier S i * (h/(i.energy+j.energy)) := by
  have hh := G.hh
  unfold entry multiplier
  rw [add_comm j.energy]
  field_simp

theorem reversed_norm (S : Finset (Level L a c h)) (hi : i ∈ S) :
    ‖packet S Level.energy h (entry S Level.energy i)‖^2 = h/(2*i.energy) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (reversed_gram G.positive (energy_injective _ _ _ _) G.hh hi i).trans
    ((gram_scaled G.positive G.hh i i).trans (by rw [two_mul]))

end Gapped

end BoundaryControl.Proof.Spectrum
