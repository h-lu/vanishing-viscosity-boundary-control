module

public import Solution.Sample

/-! Exponential envelopes for an averaged observed flux before and after extraction of a single pole. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}


theorem sample_decay (S : Finset (Level L a c h)) (b : Level L a c h → ℝ)
    (hh : 0 < h) (hs : h ≤ d) (ht : 0 ≤ t) (hr : 0 < r)
    (he : ∀ j ∈ S, d < j.energy) (hu : ‖tilted S b d‖ ≤ amplitude S d) :
    |sample S b r t| ≤ Real.exp ((logProduct S d - d*t)/h) := by
  rw [sub_div,Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
  exact (sample_tilt S b hh hs ht hr he).trans hu

variable (G : Gapped L a c h)
include G

theorem response_regular (hi : i ∉ S) (hs : h ≤ d) (ht : 0 ≤ t) (hr : 0 < r)
    (he : ∀ j ∈ insert i S, d < j.energy) (hf : h ≤ i.energy-d) :
    |response S i r t| ≤ Real.exp ((logProduct S d - d*t)/h) := by
  have hk : 1 ≤ freq d i := by rw [freq,Level.rate,← sub_div]; exact (one_le_div G.hh).mpr hf
  have hn := (tilted_regular G hi (G.hh.le.trans hs) he).trans
    (mul_le_of_le_one_right (amplitude_pos _ _).le (kernel_le_one hk))
  rw [sub_div,Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
  exact (sample_tilt _ _ G.hh hs ht hr he).trans hn

theorem response_crossed (hi : i ∉ S) (hs : h ≤ d) (ht : 0 ≤ t) (hr : 0 < r)
    (he : ∀ j ∈ S, d+(d-i.energy) < j.energy) (hf : h ≤ d-i.energy) :
    |response S i r t - Real.exp ((logProduct S i.energy-i.energy*t)/h)/(i.rate+r)| ≤
      Real.exp ((logProduct S d - d*t)/h) := by
  have h₀ := G.hh.trans_le hf
  have hd := sub_pos.mp h₀
  have hk : 1 ≤ d/h-i.rate := by
    rw [Level.rate,← sub_div]
    exact (one_le_div G.hh).mpr hf
  have hn := (tilted_crossed G hi hd he).trans
    (mul_le_of_le_one_right (amplitude_pos _ _).le (kernel_le_one hk))
  have hw (j : Level L a c h) (hj : j ∈ S) : d < j.energy := by linarith [he _ hj]
  have hh := sample_decay S (probe S i) G.hh hs ht hr hw hn
  have hp : probe S i i * (Real.exp (-i.rate*t)/(i.rate+r)) =
      Real.exp ((logProduct S i.energy-i.energy*t)/h)/(i.rate+r) := by
    rw [probe_main G.hh hi (G.positive i) (fun j hj => hd.trans (hw _ hj)),
      amplitude,← mul_div_assoc,← Real.exp_add,Level.rate,
      show logProduct S i.energy/h + -(i.energy/h)*t =
        (logProduct S i.energy-i.energy*t)/h by ring]
  rw [response,sample,Finset.sum_insert hi,hp,add_sub_cancel_left]
  exact hh

end BoundaryControl.Proof.Spectrum.Forward
