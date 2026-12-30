module

public import Solution.GaugeScale

/-! Pointwise convergence of the normalized spatial profile along actual moving levels. -/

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


variable (B : Band L a c 0)
include B


theorem coefficient_near (t : ℝ) (he : 0 < ε) :
    ∀ᶠ u in Moving.near L a c E, ∀ x ∈ Icc 0 t,
      |endQ u.i (u.h*x)-(V a L-E)| ≤ ε := by
  have h₁ := Moving.zero (L := L) (a := a) (c := c) (E := E)
  have h₂ := (Moving.energy (L := L) (a := a) (c := c) (E := E)).sub_const E
  have h₃ := ((h₁.mul_const B.N).add ((h₁.mul_const t).const_mul B.N)).add h₂.abs
  simp only [zero_mul,mul_zero,sub_self,abs_zero,add_zero] at h₃
  filter_upwards [h₃.eventually_le_const he,Moving.small.eventually (scale_room B.hL t),
    Moving.small.eventually self_mem_nhdsWithin] with u hu hl (hh : 0 < u.h) x hx
  have hi := rev_mem (Amplitude.scale_mem hh (Icc_subset_Icc_right hl hx))
  have hj := edge_variation B hh hi
  rw [sub_sub_cancel] at hj
  have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 hh.le) B.npos.le
  unfold endQ
  convert (abs_sub _ _).trans
    ((add_le_add (hj.trans (add_le_add le_rfl hk)) (le_refl |u.i.energy-E|)).trans hu) using 2
  ring

theorem back_limit (ht : 0 < t) :
    Tendsto (fun u => back u.i (u.h*t)) (Moving.near L a c E)
      (𝓝 (sine (V a L-E) t)) := by
  refine difference_limit (l₀ := Moving.near L a c E) (k := V a L-E) (q := fun u x => endQ u.i (u.h*x))
    (w := fun u x => speedBack u.i (u.h*x))
    (u := fun u x => back u.i (u.h*x)) ht ?_ (fun _ he => coefficient_near B (E := E) t he)
  filter_upwards [Moving.gap B,Moving.small.eventually (scale_room B.hL t)] with u hg hl
  obtain ⟨G⟩ := hg
  exact ⟨(back_scaled G.H u.i).mono hl,by rw [mul_zero,back_zero],
    by rw [mul_zero,speed_zero G]⟩

theorem scaled_limit (ht : 0 < t) :
    Tendsto (fun u => scaled u.i t) (Moving.near L a c E) (𝓝 (model L a E t)) :=
  ((loss_limit B ht).comp Moving.small).mul (back_limit B ht)

end BoundaryControl.Proof.Endpoint.Rescale
