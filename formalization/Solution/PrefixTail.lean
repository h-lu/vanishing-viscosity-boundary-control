module

public import Solution.PrefixProduct

/-! Passing the prefix determinant through finite spectral windows, with an arbitrarily small linear growth allowance. -/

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

variable {f g : ℝ → ℝ} {x y : ℝ} {z : ℂ}
variable {U : Finset (Level x a c h)}

namespace Prefix


open Spectrum.Determinant

theorem tail (G : Gapped L a c h) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖G.H.det z‖ ≤ ‖G.H.det 0‖ *
      (‖poly (G.window R) z‖ * Real.exp (ε*‖z‖)) := by
  let v := fun i : Level L a c h => i.energy⁻¹
  let A := ∑' i, v i
  have hu : Tendsto (fun R => ∑ i ∈ G.window R, v i) atTop (𝓝 A) :=
    G.summable.hasSum.comp G.cofinal
  filter_upwards [hu.eventually_const_le (show A-ε < A by linarith)] with R hR z
  have hn := G.det_ne (z := 0) le_rfl
  have ha : Tendsto (fun S : Finset (Level L a c h) => poly S z) atTop
      (𝓝 (G.H.det z / G.H.det 0)) := G.hasProd _
  have hl := ha.norm.const_mul ‖G.H.det 0‖
  rw [norm_div,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hn)] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (G.window R)] with S hS
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₁ : ∑ i ∈ S, v i ≤ A :=
    G.summable.sum_le_tsum S (fun i _ => (inv_pos.mpr (G.positive i)).le)
  have h₂ : ∑ i ∈ S \ G.window R, v i ≤ ε := by
    linarith only [Finset.sum_sdiff hS (f := v),h₁,hR]
  have h₃ (i : Level L a c h) : ‖atom i.energy z‖ ≤ Real.exp (v i * ‖z‖) := by
    apply (norm_sub_le (1:ℂ) (z/i.energy)).trans
    rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (G.positive i),
      div_eq_mul_inv,mul_comm ‖z‖,add_comm]
    exact Real.add_one_le_exp _
  rw [poly,poly,← Finset.prod_sdiff hS,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h₃ i)).trans
  rw [← Real.exp_sum,← Finset.sum_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

theorem at_zero (G : Gapped L a c h) (hx : x ∈ Icc 0 L) :
    ‖G.H.Y 0 x‖ ≤ G.B.pref * Real.exp (P x a/h) := by
  have hr := (G.H.flow (-0)).transfer G.B.hL G.hh (G.H.y_zero _) G.B.κ_pos
    G.B.beta_pos.le ((cont_V G.B.ha.continuousOn).add continuousOn_const)
    (G.B.klower (le_refl (0:ℝ)))
    (root_smooth G.B.ha (G.B.shifted (le_refl (0:ℝ)))).continuousOn
    (fun _ ht => G.B.forward_speed G.hh (le_refl (0:ℝ)) ht) hx
  rw [G.H.vel_zero,abs_one,mul_one,← integral_dx hx.1,neg_zero] at hr
  rw [← Complex.ofReal_zero,← G.H.y_eq 0 hx,Complex.norm_real,Real.norm_eq_abs,
    ← zero_action x a]
  exact hr

theorem Y_estimate (G : Gapped L a c h) (hh : h*G.B.N ≤ Band.gap L a 0)
    (hx : x ∈ Icc 0 L) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℂ,
      ‖G.H.Y z x‖ ≤ G.B.pref * Real.exp (P x a/h) *
        ((∏ i ∈ G.window R, major z i.energy) * Real.exp (ε*‖z‖)) := by
  have hp := G.B.pref_pos
  rcases hx.1.eq_or_lt with ht|ht
  · subst x
    refine Eventually.of_forall fun R z => ?_
    rw [G.H.Y_zero,norm_zero]
    have h₁ := Finset.prod_pos (s := G.window R) (f := fun i => major z i.energy)
      fun _ _ => major_pos _ _
    positivity
  have hx' : x ∈ Ioc 0 L := ⟨ht,hx.2⟩
  obtain ⟨Gx⟩ := gapped G hh hx'
  filter_upwards [tail Gx hε] with R hR z
  have hu := product_bound G hx' z (Gx.window R) (fun _ hi => Gx.mem_window.mp hi)
  rw [det G.H Gx.H hx.2]
  apply (hR z).trans
  rw [← det G.H Gx.H hx.2]
  exact mul_le_mul (at_zero G hx) (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    (by positivity) (by positivity)

end Prefix

end BoundaryControl.Proof.Short
