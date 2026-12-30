module

public import Solution.DetLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The constant-coefficient limit of the reversed Dirichlet equation, through zero wave number. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Rescale

open Spectrum Turning Short Edge Distribution HalfLine
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {v₁ v₂ q₁ q₂ u₁ u₂ : ℝ → ℝ}


def sine (k x : ℝ) : ℝ :=
  if 0 < k then Real.sinh (Real.sqrt k*x)/Real.sqrt k
  else if k < 0 then Real.sin (Real.sqrt (-k)*x)/Real.sqrt (-k)
  else x

def cosine (k x : ℝ) : ℝ :=
  if 0 < k then Real.cosh (Real.sqrt k*x)
  else if k < 0 then Real.cos (Real.sqrt (-k)*x)
  else 1

theorem sine_zero (k : ℝ) : sine k 0 = 0 := by simp [sine]
theorem cosine_zero (k : ℝ) : cosine k 0 = 1 := by simp [cosine]

theorem wave_derivatives (k x : ℝ) :
    HasDerivAt (sine k) (cosine k x) x ∧
      HasDerivAt (cosine k) (k*sine k x) x := by
  rcases lt_trichotomy 0 k with hk|hk|hk
  · have hp := Real.sqrt_pos_of_pos hk
    have ht := (hasDerivAt_id' x).const_mul (Real.sqrt k)
    have hs : sine k = fun t => Real.sinh (Real.sqrt k*t)/Real.sqrt k := by
      ext; simp [sine,hk]
    have hc : cosine k = fun t => Real.cosh (Real.sqrt k*t) := by
      ext; simp [cosine,hk]
    rw [hs,hc]
    constructor
    · convert ht.sinh.div_const (Real.sqrt k) using 1
      field_simp
    convert ht.cosh using 1
    field_simp
    rw [Real.sq_sqrt hk.le]
  · subst k
    have hs : sine 0 = id := by ext; simp [sine]
    have hc : cosine 0 = fun _ => 1 := by ext; simp [cosine]
    rw [hs,hc,zero_mul]
    exact ⟨hasDerivAt_id _,hasDerivAt_const ..⟩
  have hp := Real.sqrt_pos_of_pos (neg_pos.mpr hk)
  have ht := (hasDerivAt_id' x).const_mul (Real.sqrt (-k))
  have hs : sine k = fun t => Real.sin (Real.sqrt (-k)*t)/Real.sqrt (-k) := by
    ext; simp [sine,hk,hk.not_gt]
  have hc : cosine k = fun t => Real.cos (Real.sqrt (-k)*t) := by
    ext; simp [cosine,hk,hk.not_gt]
  rw [hs,hc]
  constructor
  · convert ht.sin.div_const (Real.sqrt (-k)) using 1
    field_simp
  convert ht.cos using 1
  field_simp
  rw [Real.sq_sqrt (neg_nonneg.mpr hk.le)]
  ring

theorem sine_cont (k : ℝ) : Continuous (sine k) :=
  continuous_iff_continuousAt.mpr fun t => (wave_derivatives k t).1.continuousAt

theorem wave_flow (L k : ℝ) :
    Flow L 1 (fun _ => k) (sine k) (cosine k) := by
  refine ⟨(sine_cont k).continuousOn,
    (continuous_iff_continuousAt.mpr (fun t =>
      (wave_derivatives k t).2.continuousAt)).continuousOn,?_,?_⟩
  · intro t _
    rw [div_one]; exact (wave_derivatives k t).1
  intro t _
  rw [div_one]; exact (wave_derivatives k t).2

theorem sine_pos (hk : -1 ≤ k) (hx : x ∈ Ioo 0 1) : 0 < sine k x := by
  unfold sine
  split_ifs with h h'
  · exact div_pos (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos_of_pos h) hx.1))
      (Real.sqrt_pos_of_pos h)
  · have hp := Real.sqrt_pos_of_pos (neg_pos.mpr h')
    have hl := Real.sqrt_le_one.mpr (show -k ≤ 1 by linarith)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hx.1)
      ((mul_le_of_le_one_left hx.1.le hl).trans_lt (hx.2.trans (by linarith [Real.two_le_pi])))) hp
  exact hx.1

end BoundaryControl.Proof.Endpoint.Rescale
