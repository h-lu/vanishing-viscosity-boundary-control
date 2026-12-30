module

public import Solution.ReversedMode

/-! Continuous representatives on the actual interval, with an exponential bound independent of the level and viscosity. -/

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


theorem scaled_cont (H : Medium L a c h) (i : Level L a c h) :
    ContinuousOn (scaled i) (Icc 0 (L/h)) := by
  have hp := rev_cont (cont_p H.ha.continuousOn)
  have hi := hp.intervalIntegrable_of_Icc (μ := volume) H.hL.le
  have hc : ContinuousOn (fun t => ∫ x in (0:ℝ)..t, p a (L-x)) (Icc 0 L) := by
    simpa only [uIcc_of_le H.hL.le] using
      intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc (a := 0) (b := L))
  exact ((Amplitude.scale_cont H.hh hc).div_const h).neg.rexp.mul (back_scaled H i).uc

variable (B : Band L a c 0)
include B


theorem scaled_decay (G : Gapped L a c h) (hd : Gain L a d) (he : m L a/2 ≤ i.energy)
    (ht : t ∈ Icc 0 (L/h)) :
    |scaled i t| ≤ B.pref*Real.exp (-d*t) := by
  have hp := rev_cont (cont_p B.ha.continuousOn)
  have hx := Amplitude.scale_mem G.hh ht
  have ht' := (back_flow G.H i).transfer B.hL G.hh (back_zero _) B.κ_pos B.beta_pos.le
    ((rev_cont (cont_V B.ha.continuousOn)).add continuousOn_const)
    (fun _ hs => B.klower (G.positive i).le _ (rev_mem hs)) (p := fun x => p a (L-x)-d)
    (hp.sub continuousOn_const) (fun _ hu => backward B hd G.hh he hu) hx
  have hi := (hp.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  rw [speed_zero G,abs_one,mul_one,
    intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at ht'
  rw [scaled,loss,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,Band.pref]
  congr 2
  have := G.hh
  field_simp
  ring

end BoundaryControl.Proof.Endpoint.Rescale
