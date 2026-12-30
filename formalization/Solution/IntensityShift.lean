module

public import Solution.WaveLimit

/-! Relative replacement of the two traces by the allowed stress for nearby energies. -/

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


def stress (l r y : ℝ) (i : Level L a c h) :=
  if i.energy ∈ Icc l r then i.stress y else 0

def localSize (N K : ℝ) := K+(2*K+1+N)*(2*K)^2

theorem shift_error {v p c : ℝ} (hr : 0 ≤ ρ) (hs : ρ ≤ 1) :
    |(v^2+c*p^2)-((v+ρ*p)^2+k^2*p^2)| ≤
      ρ*(v+ρ*p)^2 + (2*ρ+|c-k^2|)*p^2 := by
  have hj : ρ^2 ≤ ρ := pow_le_of_le_one hr hs (by decide)
  have h₁ : ρ^2*p^2 ≤ ρ*p^2 := mul_le_mul_of_nonneg_right hj (sq_nonneg p)
  have h₂ : |2*ρ*(v+ρ*p)*p| ≤ ρ*((v+ρ*p)^2+p^2) := by
    rw [abs_le]
    constructor <;> linarith only [mul_nonneg hr (sq_nonneg (v+ρ*p+p)),
      mul_nonneg hr (sq_nonneg (v+ρ*p-p))]
  rw [abs_le]
  constructor <;> linarith only [h₁,(abs_le.mp h₂).1,(abs_le.mp h₂).2,sq_nonneg (ρ*p),
    mul_le_mul_of_nonneg_right (le_abs_self (c-k^2)) (sq_nonneg p),
    mul_le_mul_of_nonneg_right (neg_le_abs (c-k^2)) (sq_nonneg p)]

namespace Parameters

variable (H : Parameters L y s k r K a c)
include H


theorem near (B : Band L a c 0) (hh : 0 < h) (he : 0 < η)
    (hi : |i.energy-s| ≤ δ) (ha : h+η ≤ δ) (hs : δ*K ≤ 1) :
    |i.stress y-intensity y (shift L h y η k) k i| ≤
      δ*localSize B.N K*intensity y (shift L h y η k) k i := by
  let R := shift L h y η k
  let U := h*D L i.φ y+R*i.φ y
  let I₀ := intensity y R k i
  have hj := H.shift_bound hh he
  have hK := H.pos
  have hN := B.npos
  have hr : R ≤ δ*K := hj.2.trans (mul_le_mul_of_nonneg_right ((add_comm η h).trans_le ha) hK.le)
  have hd := (add_pos hh he).trans_le ha
  have hp : |i.energy-Q L a c h y-k^2| ≤ δ+δ*B.N := by
    rw [H.exactK,Q,show i.energy-(V a y+h*W L a c y)-(s-V a y) =
      (i.energy-s)-h*W L a c y by ring]
    refine (abs_sub _ _).trans (add_le_add hi ?_)
    rw [abs_mul,abs_of_pos hh]
    exact mul_le_mul ((le_add_of_nonneg_right he.le).trans ha)
      (B.W_bound _ (Ioo_subset_Icc_self H.cut)) (abs_nonneg _) hd.le
  have hx : i.φ y^2 ≤ (2*K)^2*I₀ := by
    have hk : 1 ≤ 2*K*k := by linarith [(div_le_iff₀ (mul_pos (by norm_num) H.freq)).mp H.kMin]
    have hw := pow_le_pow_left₀ zero_le_one hk 2
    rw [one_pow,mul_pow] at hw
    apply (le_mul_of_one_le_left (sq_nonneg _) hw).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg U)) (sq_nonneg _)
  have hz : U^2 ≤ I₀ := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply (shift_error hj.1.le (hr.trans hs)).trans
  apply (add_le_add (mul_le_mul hr hz (sq_nonneg _) (by positivity))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) hp) hx
      (sq_nonneg _) (by positivity))).trans_eq
  unfold localSize I₀ R
  ring

end Parameters

end BoundaryControl.Proof.Endpoint.Wave
