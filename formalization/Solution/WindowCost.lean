module

public import Solution.WindowState
public import Solution.PointBound

/-! The operator norm brackets for the unchanged control cost with the explicit finite-time tail loss. -/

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


variable (G : Gapped L a c h) (B : Band L a c 0)

include G in
theorem time_upper (ht : 0 ≤ T) (hg : Groups u₀ S b₀) :
    (∫ t, u₀.out t^2 ∂dx T) ≤ h*‖input S b₀‖^2 := by
  have hv : packet S Level.energy h b₀ =ᵐ[HalfLine.measure] u₀.out := by
    rw [hg.signal_eq]
    exact packet_ae S G.positive G.hh b₀
  rw [← packet_scale G,half_split hv ht]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem necessary (hn : Negative L a) (hC : 0 ≤ C)
    (hc : cost L a c h (starTime L a) ≤ ENNReal.ofReal C)
    (S : Finset (Level L a c h)) : ‖op G B S‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro z
  obtain ⟨u,hg⟩ := groups_realized G.H S (coefficient S z)
  have hs := (cost_le_iff B.hL B.ha hC).mp hc u
  rw [state_norm G B hn hg (fun _ _ => rfl)] at hs
  have ht := time_upper G (time_pos B).le hg
  have hj := hs.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow]
  rw [mul_left_comm (C^2) h] at hj
  exact (le_of_mul_le_mul_left hj G.hh).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (projection_norm G S z) 2)
      (sq_nonneg _))

theorem sufficient (hn : Negative L a) (hC : 0 ≤ C)
    (hm : Margin L a c h (starTime L a) d γ)
    (hu : ∀ᶠ R in atTop, ‖op G B (G.window R)‖^2 ≤ C^2*(1-lateFactor h d γ^2/2)) :
    cost L a c h (starTime L a) ≤ ENNReal.ofReal C := by
  rw [cost_le_iff B.hL B.ha hC]
  intro u
  obtain ⟨R,hr,b,hg⟩ := (hu.and (G.cofinal.eventually (extend_groups B.hL u))).exists
  let S := G.window R
  let z := input S b
  rw [state_norm G B hn hg (fun _ hi => recover G b hi)]
  have ht := hm.finite_observation B hg
  rw [packet_scale G] at ht
  calc
    _ ≤ h * (‖op G B S‖ * ‖z‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((op G B S).le_opNorm z) _)
        G.hh.le
    _ ≤ h * (C^2*(1-lateFactor h d γ^2/2)*‖z‖^2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) G.hh.le
    _ = C^2*((1-lateFactor h d γ^2/2)*(h*‖z‖^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)

end BoundaryControl.Proof.Endpoint.Response
