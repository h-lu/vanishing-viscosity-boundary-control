module

public import Solution.KernelDecay

/-! Combination of the shifted determinant, the prefix estimate and the unused inverse-frequency margin. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {σ K : ℝ} {z : ℂ}
open Contour

variable {d σ γ X τ : ℝ} {ζ : ℂ}
open Bend


def residualCost (S : Finset (Level L a c h)) (Ω d σ : ℝ) :=
  gross S Ω Ω + toll S Ω d - σ*Ω/2

def tailBudget (G : Gapped L a c h) (Ω γ x R : ℝ) :=
  ∀ z : ℂ, ‖G.H.Y z x‖ ≤ G.B.pref * Real.exp (P x a/h) *
    ((∏ i ∈ G.window R, Prefix.major z i.energy) * Real.exp (γ/(2*Ω)*‖z‖))

private theorem margin {u p y : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hγ : 0 < γ)
    (hs : 1 ≤ s) (hm : 2*γ ≤ Ω*(σ-u)/2) (hp : p - σ*Ω/2 ≤ r)
    (hy : y ≤ s) (hv : v ≤ γ*s) :
    -s*(σ*Ω/(2*h)) + v + (p+Ω*u/2*(s-1))/h ≤ r/h + 2*γ + -γ*y := by
  have hw : -s*(σ*Ω/(2*h)) + v + (p+Ω*u/2*(s-1))/h =
      (p-σ*Ω/2-Ω*(σ-u)/2*(s-1))/h + v := by ring
  rw [hw]
  have hn : 2*γ*(s-1)*h ≤ Ω*(σ-u)/2*(s-1) :=
    (mul_le_of_le_one_right (mul_nonneg (by positivity) (sub_nonneg.mpr hs)) hh').trans
      (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hs))
  have he : (p-σ*Ω/2-Ω*(σ-u)/2*(s-1))/h ≤ r/h-2*γ*(s-1) := by
    rw [div_le_iff₀ hh,sub_mul,div_mul_cancel₀ _ hh.ne']
    linarith only [hp,hn]
  linarith only [he,hv,mul_le_mul_of_nonneg_left hy hγ.le]

theorem net_gain (G : Gapped L a c h) (hΩ : 0 < Ω) (hd : 1 < d)
    (hh : h ≤ 1) (hγ : 0 < γ) (hp : residualCost (G.window R) Ω d σ ≤ r)
    (hm : 2*γ ≤ Ω*(σ-span (G.window R) Ω)/2) (t : ℝ) :
    -(Bend.path d t).re*(σ*Ω/(2*h)) + γ/(2*Ω)*‖energy Ω (Bend.path d t)‖ +
      (gross (G.window R) Ω Ω + toll (G.window R) Ω d +
        Ω*span (G.window R) Ω/2*(radius d t-1))/h ≤
      r/h + 2*γ + -γ*|t| := by
  have hi : |(Bend.path d t).im| ≤ (Bend.path d t).re := by
    rw [path_im,path_re]
    exact abs_le_radius d t
  rw [path_re]
  apply margin G.hh hh hγ (hd.le.trans (shift_le_radius _ _)) hm hp (abs_le_radius _ _)
  apply (mul_le_mul_of_nonneg_left (energy_norm hΩ (inside hd t) hi)
    (by positivity : 0 ≤ γ/(2*Ω))).trans_eq
  rw [path_re]
  field_simp

def samples (S : Finset (Level L a c h)) (Ω : ℝ) :=
  cauchy S (node Ω ∘ Level.energy) (mass S (node Ω ∘ Level.energy))

theorem net_kernel (G : Gapped L a c h) (A : SetUp (G.window R) T Ω σ)
    (hK : 0 < K) (hb : KernelBound Ω d T σ K)
    (hd : 1 < d) (hd' : (d-1)*(2*Ω) ≤ Band.gap L a 0)
    (hh : h ≤ 1) (hγ : 0 < γ) (hp : residualCost (G.window R) Ω d σ ≤ r)
    (hm : 2*γ ≤ Ω*(σ-span (G.window R) Ω)/2) (ht : tailBudget G Ω γ x R)
    (hz : z.re = 0) (t : ℝ) :
    ‖slitKernel A x z (Bend.path d t) * samples (G.window R) Ω (Bend.path d t)‖ ≤
      2*K*G.B.pref*Real.exp (2*γ) * Real.exp ((r+P x a)/h) * Real.exp (-γ*|t|) := by
  have hi : |(Bend.path d t).im| ≤ (Bend.path d t).re := by
    rw [path_im,path_re]
    exact abs_le_radius d t
  have hx := hb A x hh hz (show d ≤ (Bend.path d t).re by rw [path_re]; exact shift_le_radius _ _) hi
  have hf := paired_cauchy G A.hΩ hd hd' (G.window R) t
  have hh' := G.B.pref_pos
  have he := Real.exp_le_exp.mpr (net_gain G A.hΩ hd hh hγ hp hm t)
  let ζ := Bend.path d t
  let q := γ/(2*Ω)*‖energy Ω ζ‖
  let p := -(Bend.path d t).re*(σ*Ω/(2*h))
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (hx.trans
    (mul_le_mul_of_nonneg_left (ht _) (by positivity))) (norm_nonneg _)).trans
  have hv := mul_le_mul_of_nonneg_left hf (show 0 ≤ K*Real.exp p *
    (G.B.pref * Real.exp (P x a/h)) * Real.exp q by positivity)
  have hu := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*K*G.B.pref * Real.exp (P x a/h) by positivity)
  rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add] at hu
  apply le_trans _ (hv.trans _)
  · unfold samples p q ζ
    exact le_of_eq (by ring)
  apply le_trans _ (hu.trans _)
  · unfold p q ζ
    exact le_of_eq (by ring)
  rw [add_div,Real.exp_add]
  exact le_of_eq (by ring)

end BoundaryControl.Proof.Short
