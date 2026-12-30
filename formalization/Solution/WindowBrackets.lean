module

public import Solution.WindowCost
public import Solution.PositiveCritical

/-! Closing both cost inequalities against the limiting norm, also when it is zero. -/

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


variable (B : Band L a c 0) {A : Operator}

theorem lower (hn : Negative L a) (ha : Approaches B A) (hc : 0 ≤ C) (ht : C < ‖A‖) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal C < cost L a c h (starTime L a) := by
  filter_upwards [gapped_eventually B,ha _ (sub_pos.mpr ht)] with h hg hh
  let G := hg.some
  obtain ⟨R,hr⟩ := (hh G).exists
  apply lt_of_not_ge
  intro hb
  have he := necessary G B hn hc hb (G.window R)
  rw [dist_eq_norm] at hr
  linarith only [he,hr,(abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt hr)).1]

theorem upper (hn : Negative L a) (ha : Approaches B A) (ht : ‖A‖ < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), cost L a c h (starTime L a) ≤ ENNReal.ofReal C := by
  obtain ⟨d,γ,hd,hγ,hm⟩ := margin_exists B (sub_pos.mp (slope_pos B))
  obtain ⟨K,hk,hc⟩ := exists_between ht
  have hp := (norm_nonneg A).trans hk.le
  have ht' : Tendsto (fun h => C^2*(1-lateFactor h d γ^2/2)) (𝓝[>] (0:ℝ)) (𝓝 (C^2)) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,mul_one] using
      ((((lateFactor_zero hd hγ).pow 2).div_const 2).const_sub 1).const_mul (C^2)
  have hlt : K^2 < C^2 := by nlinarith
  filter_upwards [gapped_eventually B,hm,ha _ (sub_pos.mpr hk),
    ht'.eventually_const_lt hlt] with h hg hh ha' hh'
  let G := hg.some
  apply sufficient G B hn (hp.trans hc.le) hh
  filter_upwards [ha' G] with R hr
  rw [dist_eq_norm] at hr
  have he : ‖op G B (G.window R)‖ ≤ K := by
    linarith only [(abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt hr)).2]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans hh'.le

include B in
theorem cost_limit (hn : Negative L a) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      Tendsto (fun h => cost L a c h (starTime L a)) (𝓝[>] (0:ℝ)) (𝓝 K) ∧
      (0 < K ↔ 0 < volume (Z L a)) := by
  obtain ⟨A,ha,hp⟩ := window_limit B
  exact ⟨ENNReal.ofReal ‖A‖,ENNReal.ofReal_lt_top,
    Critical.extended_limit (norm_nonneg A) (fun _ => lower B hn ha) (fun _ => upper B hn ha),
    ENNReal.ofReal_pos.trans hp⟩

end BoundaryControl.Proof.Endpoint.Response
