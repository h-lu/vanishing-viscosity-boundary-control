module

public import Solution.Probe

/-! Both real tilt estimates for the reflected observation. The larger tilt removes precisely one level. -/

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


def freq (d : ℝ) (j : Level L a c h) := j.rate - d/h

def tilted (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) (d : ℝ) :=
  synth S (freq d) b

theorem freq_pos (hh : 0 < h) (he : d < i.energy) : 0 < freq d i := by
  rw [freq,Level.rate,← sub_div]
  exact div_pos (sub_pos.mpr he) hh

theorem tilt_eval (S : Finset (Level L a c h)) (i : Level L a c h) (d s : ℝ) :
    (∑ j ∈ insert i S, probe S i j / (freq d j + s)) = transform S i (s-d/h) := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [freq,sub_add_eq_add_sub,add_sub_assoc]

variable (G : Gapped L a c h)
include G

theorem tilted_regular (hi : i ∉ S) (hd : 0 ≤ d)
    (he : ∀ j ∈ insert i S, d < j.energy) :
    ‖tilted (insert i S) (probe S i) d‖ ≤ amplitude S d * ‖kernel (freq d i)‖ := by
  have he' (j : Level L a c h) (hj : j ∈ insert i S) := freq_pos G.hh (he j hj)
  have hr : ∀ j ∈ S, d/h < j.rate :=
    fun j hj => sub_pos.mp (he' j (Finset.mem_insert_of_mem hj))
  rw [amplitude_eq S G.hh hd (fun j hj => he j (Finset.mem_insert_of_mem hj))]
  refine regular_bound _ _ _ he' S (div_nonneg hd G.hh.le) hr
    (he' i (Finset.mem_insert_self _ _)) ?_
  intro s hs
  rw [tilt_eval,transform_eq G hi,freq,sub_add_eq_add_sub,add_sub_assoc]
  intro j hj
  rw [← add_sub_assoc,← sub_add_eq_add_sub]
  exact add_pos (he' _ hj) hs

theorem tilted_crossed (hi : i ∉ S) (hd : i.energy < d)
    (he : ∀ j ∈ S, d + (d-i.energy) < j.energy) :
    ‖tilted S (probe S i) d‖ ≤ amplitude S d * ‖kernel (d/h-i.rate)‖ := by
  have hp := G.positive i
  have hh := G.hh
  have hd' := hp.trans hd
  have hv : 0 < d/h-i.rate := sub_pos.mpr ((div_lt_div_iff_of_pos_right hh).mpr hd)
  have ha (j : Level L a c h) (hj : j ∈ S) : d < j.energy := by linarith [he j hj]
  have hr (j : Level L a c h) (hj : j ∈ S) : d/h < j.rate :=
    (div_lt_div_iff_of_pos_right hh).mpr (ha j hj)
  have hw (j : Level L a c h) (hj : j ∈ S) : d/h - i.rate < freq d j := by
    rw [freq,Level.rate,Level.rate,← sub_div,← sub_div,div_lt_div_iff_of_pos_right hh]
    linarith [he j hj]
  rw [amplitude_eq S hh hd'.le ha]
  refine crossed_bound _ _ _ hw S (div_nonneg hd'.le hh.le) hr hv ?_
  intro s hs
  have hq : ∀ j ∈ insert i S, 0 < j.rate + (s-d/h) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · linarith
    · linarith [hr j hj]
  have hv' : d/h-i.rate-d/h = -(i.energy/h) := by rw [Level.rate]; ring
  have hl := transform_eq G hi hq
  rw [transform,Finset.sum_insert hi,probe_main hh hi hp (fun j hj => hd.trans (ha j hj)),
    amplitude_eq S hh hp.le (fun j hj => hd.trans (ha j hj))] at hl
  rw [hv',sub_div,show s-(d/h-i.rate) = i.rate+(s-d/h) by ring]
  simp only [freq,sub_add_eq_add_sub,add_sub_assoc]
  exact eq_sub_of_add_eq' hl

end BoundaryControl.Proof.Spectrum.Forward
