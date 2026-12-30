module

public import Solution.Stress

/-! Uniform pointwise control of both components of a normalized level, prior to exponential attenuation. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


namespace Band

variable (B : Band L a c 0)

def pointFactor := (1+B.C)/(2*κ L a 0)
def stressFactor (L : ℝ) (a : ℝ → ℝ) (M : ℝ) := 2/L + 2*M / gap L a 0
def fluxFactor (M K : ℝ) := 2 * (stressFactor L a M + (2*K^2+B.N)*B.pointFactor)

theorem pointFactor_pos : 0 < B.pointFactor :=
  div_pos (add_pos zero_lt_one B.cpos) (mul_pos (by norm_num) B.κ_pos)

include B in
theorem stressFactor_pos {M : ℝ} (hm : 0 ≤ M) : 0 < stressFactor L a M :=
  add_pos_of_pos_of_nonneg (div_pos (by norm_num) B.hL)
    (div_nonneg (by positivity) B.gap_pos.le)

theorem fluxFactor_pos {M : ℝ} (hm : 0 ≤ M) (K : ℝ) : 0 < B.fluxFactor M K := by
  have := B.pointFactor_pos
  have := B.npos
  have := B.stressFactor_pos hm
  unfold fluxFactor
  positivity

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


variable {M K k : ℝ}

theorem φ_square (hh : h ≤ 1) (i : Level L a c h) (hx : x ∈ Icc 0 L) :
    i.φ x^2 ≤ G.B.pointFactor * (i.energy/h) := by
  have hu := G.B.point_upper G.hh G.bound (z := 0) le_rfl i.smooth i.left i.right hx
  rw [eForm,form_mode G.H i.mode i.smooth i.left i.right,i.norm,mul_one,zero_mul,add_zero] at hu
  rw [Band.pointFactor,div_mul_div_comm]
  have hk := G.B.κ_pos
  have hp := G.positive i
  have hs := G.hh
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hu,mul_le_mul_of_nonneg_right (G.B.κ_le (z := 0) le_rfl hx)
      (mul_nonneg hs.le (sq_nonneg (i.φ x))),
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left G.B.cpos.le hh) hp.le]

include G in
theorem stress (hm : 0 ≤ M) (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M)
    (i : Level L a c h) (hx : x ∈ Icc 0 L) :
    i.stress x ≤ Band.stressFactor L a M * i.energy := by
  refine (i.stress_upper G hm hb hx).trans ?_
  rw [Band.stressFactor,add_mul,div_mul_eq_mul_div]
  apply add_le_add le_rfl
  exact le_trans (div_mul_cancel₀ _ G.B.gap_pos.ne').symm.le
    (mul_le_mul_of_nonneg_left (G.energy i) (div_nonneg (by positivity) G.B.gap_pos.le))

theorem point_flux (hh : h ≤ 1) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ K) (hk : k^2 ≤ K^2)
    (i : Level L a c h) (hx : x ∈ Icc 0 L) :
    (h * D L i.φ x - k * i.φ x)^2 ≤ G.B.fluxFactor M K * (i.energy/h) := by
  have h₁ := G.stress hm hb i hx
  have h₂ : i.stress x ≤ Band.stressFactor L a M * (i.energy/h) :=
    h₁.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ G.hh).mpr (mul_le_of_le_one_right (G.positive i).le hh))
      (G.B.stressFactor_pos hm).le)
  have hq : Q L a c h x ≤ K^2+G.B.N := by
    apply add_le_add (pow_le_pow_left₀ (p_nonneg _ x) (hr _ hx) 2)
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (G.B.W_bound _ hx)) G.hh.le).trans
      (mul_le_of_le_one_left G.B.npos.le hh)
  have h₃ : (Q L a c h x-i.energy+k^2) * i.φ x^2 ≤
      (2*K^2+G.B.N)*(G.B.pointFactor * (i.energy/h)) := by
    have := G.B.npos
    exact (mul_le_mul_of_nonneg_right (show Q L a c h x-i.energy+k^2 ≤ 2*K^2+G.B.N by
      linarith [G.positive i]) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (G.φ_square hh i hx) (by positivity))
  unfold Level.stress at h₂
  unfold Band.fluxFactor
  linarith only [h₂,h₃,sq_nonneg (h * D L i.φ x + k * i.φ x)]

end Gapped

end BoundaryControl.Proof.Spectrum
