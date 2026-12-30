module

public import Solution.DamperLip
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Continuous test functions supported strictly inside a regular patch. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Average

open Spectrum Turning Short Wave
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {J : Patch L a c} {f g : ℝ → ℝ}


structure Localized (J : Patch L a c) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  cut : ∃ s t, J.l < s ∧ s < t ∧ t < J.r ∧ ∀ x, f x ≠ 0 → x ∈ Icc s t

namespace Localized
variable (H : Localized J f)
include H

theorem interior (hx : f x ≠ 0) : x ∈ Ioo J.l J.r := by
  obtain ⟨s,t,hl,_,hr,h⟩ := H.cut
  exact Icc_subset_Ioo hl hr (h x hx)

theorem zero (hx : x ∉ Ioo J.l J.r) : ∀ᶠ y in 𝓝 x, f y = 0 := by
  obtain ⟨s,t,hl,_,hr,h⟩ := H.cut
  have hn : x ∉ Icc s t := fun he => hx (Icc_subset_Ioo hl hr he)
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hn] with y hy
  exact not_ne_iff.mp (fun e => hy (h _ e))

theorem mul (hg : ContinuousOn g (Icc J.l J.r)) : Localized J (fun t => f t*g t) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases he : x ∈ Ioo J.l J.r
    · exact H.cont.continuousAt.mul (hg.continuousAt (Icc_mem_nhds he.1 he.2))
    exact (continuousAt_const (y := (0:ℝ))).congr
      ((H.zero he).mono fun y hy => by simp [hy])
  obtain ⟨s,t,hl,h,hr,h'⟩ := H.cut
  exact ⟨s,t,hl,h,hr,fun x hx => h' x (left_ne_zero_of_mul hx)⟩

theorem bound : ∃ K : ℝ, 0 < K ∧ ∀ x, |f x| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (H.cont.continuousOn (s := Icc J.l J.r))
  refine ⟨|K|+1,by positivity,fun x => ?_⟩
  by_cases hz : f x = 0
  · rw [hz,abs_zero]; positivity
  rw [← Real.norm_eq_abs]
  exact (hK _ (Ioo_subset_Icc_self (H.interior hz))).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem damped (B : Band L a c 0) (h : ℝ) :
    Localized J (fun x => f x*damper J.deficit h x) :=
  H.mul (((J.gap_smooth B).continuousOn.neg.div_const _).rexp)

theorem damped_bound (B : Band L a c 0) (hh : 0 < h) (x : ℝ) :
    |f x*damper J.deficit h x| ≤ |f x| := by
  by_cases he : f x = 0
  · simp [he]
  rw [damper,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (J.gap_nonneg B
      (Ioo_subset_Icc_self (H.interior he)))) hh.le))

end Localized

end BoundaryControl.Proof.Endpoint.Average
