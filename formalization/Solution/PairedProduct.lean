module

public import Solution.PairedFactor

/-! A product bound at the finite spectral scale, with one inverse-energy trace error. -/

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


def toll (S : Finset (Level L a c h)) (Ω d : ℝ) := 4*(d-1)*Ω * weight S 0

theorem paired_product (G : Gapped L a c h) (hΩ : 0 < Ω) (hd : 1 < d)
    (hm : (d-1)*(2*Ω) ≤ Band.gap L a 0) (S : Finset (Level L a c h)) (t : ℝ) :
    ‖Bend.quotient S (node Ω ∘ Level.energy) (Bend.path d t)‖ *
      (∏ i ∈ S, Prefix.major (energy Ω (Bend.path d t)) i.energy) ≤
      Real.exp ((gross S Ω Ω + toll S Ω d + Ω*span S Ω/2*(radius d t-1))/h) := by
  have hh := G.hh
  rw [Bend.quotient,norm_prod,← Finset.prod_mul_distrib]
  apply (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (Prefix.major_pos _ _).le)
    (fun i _ => paired hΩ (G.positive i) hd (hm.trans (G.energy i)) t)).trans_eq
  rw [← Real.exp_sum]
  congr 1
  rw [eq_div_iff hh.ne',Finset.sum_mul,gross,span,spanTime,toll,weight]
  simp only [Finset.mul_sum,Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib,
    Function.comp_apply,add_zero]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem nodes_above (G : Gapped L a c h) (hΩ : 0 < Ω)
    (hm : (d-1)*(2*Ω) ≤ Band.gap L a 0) (i : Level L a c h) : d < node Ω i.energy :=
  sub_pos.mp (pos_of_mul_pos_right
    ((G.positive i).trans_le (node_gap hΩ (G.positive i) (hm.trans (G.energy i)))) (by positivity))

theorem paired_cauchy (G : Gapped L a c h) (hΩ : 0 < Ω) (hd : 1 < d)
    (hm : (d-1)*(2*Ω) ≤ Band.gap L a 0) (S : Finset (Level L a c h)) (t : ℝ) :
    ‖cauchy S (node Ω ∘ Level.energy) (mass S (node Ω ∘ Level.energy)) (Bend.path d t)‖ *
      (∏ i ∈ S, Prefix.major (energy Ω (Bend.path d t)) i.energy) ≤
      2 * Real.exp ((gross S Ω Ω + toll S Ω d + Ω*span S Ω/2*(radius d t-1))/h) := by
  have hd' := zero_lt_one.trans hd
  have hu := Bend.cauchy_bound (fun i => node_pos hΩ (G.positive i))
    (node_injective hΩ G.positive (energy_injective _ _ _ _))
    (show 0 < (Bend.path d t).re by rw [path_re]; exact radius_low hd' t)
    (S := S) (fun i _ => path_ne (nodes_above G hΩ hm i) t hd')
  apply (mul_le_mul_of_nonneg_right hu
    (Finset.prod_nonneg fun _ _ => (Prefix.major_pos _ _).le)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (paired_product G hΩ hd hm S t) (by norm_num)

end BoundaryControl.Proof.Short
