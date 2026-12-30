module

public import Solution.RightTerm

/-! Summation by the finite trace inequality, uniformly over the physical interval. -/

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


def rightFactor (B : Band L a c 0) (δ M K : ℝ) :=
  B.pref^2 * B.attenuationFactor δ M K * smoothFactor (Band.gap L a 0) *
    ((2/δ)*(2/(δ/2))^2)

theorem rightFactor_nonneg (B : Band L a c 0) (hd : 0 < δ) (hm : 0 ≤ M) (K : ℝ) :
    0 ≤ rightFactor B δ M K := by
  have := B.attenuationFactor_pos δ hm K
  have := smoothFactor_nonneg (Band.gap L a 0)
  unfold rightFactor
  positivity

variable (G : Gapped L a c h) (J : Timing L a c T Ω)

include J

theorem right_term_bound (hs : spanLimit L a c Ω < σ) (ht : σ < T)
    (A : SetUp (G.window R) T Ω σ) (hi : i ∈ G.window R) (hx : x ∈ Icc 0 L) (hz : z.re = 0)
    (hh : h ≤ 1) (hd : 0 < δ) (hu : h*G.B.N ≤ δ) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M) (hr : ∀ t ∈ Icc 0 L, p a t ≤ K)
    (hp : P L a + gain (G.window R) T Ω i.energy - 2*d L a (i.energy+2*δ) ≤ s - δ*i.energy) :
    ‖termAt A x z i‖ ≤ rightFactor G.B δ M K *
      Real.exp ((s+loss L a c T Ω+(P L a-P x a))/h) * (h/i.energy) := by
  have hh' := G.hh
  have hp' := G.B.attenuationFactor_pos δ hm K
  have hn := smoothFactor_nonneg (Band.gap L a 0)
  have hi' := G.positive i
  have hf := G.flux_decay hh hd hu hm hb hr i
  have hw := scaled_square G.hh hh hi' hd (show -(2*d L a (i.energy+2*δ)) +
      (P L a+(P L a-P x a)) + (gain (G.window R) T Ω i.energy + loss L a c T Ω) ≤
      s+loss L a c T Ω+(P L a-P x a)-δ*i.energy by linarith only [hp])
  apply (term_estimate G J hs ht A hi hx hz).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
      (by positivity : 0 ≤ h*G.B.pref^2)) (Real.exp_pos _).le) (Real.exp_pos _).le)
      (by positivity)).trans
  have hv := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ G.B.pref^2 * G.B.attenuationFactor δ M K * smoothFactor (Band.gap L a 0)
      by positivity)
  rw [add_div,add_div,Real.exp_add,Real.exp_add,← neg_mul] at hv
  unfold rightFactor
  convert hv using 1
  · field_simp
  · ring

theorem right_sum_bound (hs : spanLimit L a c Ω < σ) (ht : σ < T)
    (A : SetUp (G.window R) T Ω σ) (hx : x ∈ Icc 0 L) (hz : z.re = 0)
    (hh : h ≤ 1) (hd : 0 < δ) (hu : h*G.B.N ≤ δ) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M) (hr : ∀ t ∈ Icc 0 L, p a t ≤ K)
    (hp : ∀ i : Level L a c h, P L a + gain (G.window R) T Ω i.energy -
      2*d L a (i.energy+2*δ) ≤ s - δ*i.energy) :
    ‖sumAt A x z‖ ≤ rightFactor G.B δ M K * G.B.traceBudget *
      Real.exp ((s+loss L a c T Ω+(P L a-P x a))/h) := by
  change ‖∑ i ∈ G.window R, termAt A x z i‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i hi =>
    right_term_bound G J hs ht A hi hx hz hh hd hu hm hb hr (hp i))).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (G.trace_budget hh _)
    (mul_nonneg (rightFactor_nonneg _ hd hm _) (Real.exp_pos _).le)).trans_eq (by ring)

end BoundaryControl.Proof.Short
