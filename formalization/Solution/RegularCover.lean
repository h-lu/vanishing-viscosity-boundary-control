module

public import Solution.LawCut

/-! Every compact portion of the contacts below the terminal potential admits a single test cutoff. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Distribution

open Spectrum Turning Short Wave Average Edge
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {U W₀ : Set ℝ}


theorem bump {s t x : ℝ} (hx : x ∈ Ioo s t) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ y, b y ∈ Icc (0:ℝ) 1) ∧
      (∀ y, b y ≠ 0 → y ∈ Icc s t) ∧ (∀ᶠ y in 𝓝 x, b y = 1) := by
  let r := min (x-s) (t-x)
  have hr : 0 < r := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  let b y := max 0 (min 1 (2-2*|y-x|/r))
  refine ⟨b,by unfold b; fun_prop,fun y =>
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,fun y hy => ?_,?_⟩
  · have hp := lt_of_le_of_ne (show 0 ≤ b y from le_max_left _ _) (Ne.symm hy)
    have hh := (lt_min_iff.mp (lt_max_iff.mp hp |>.resolve_left (lt_irrefl _))).2
    have hd := (div_lt_iff₀ hr).mp (sub_pos.mp hh)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |y-x| < r by linarith only [hd])
    have h₃ : r ≤ x-s := min_le_left _ _
    have h₄ : r ≤ t-x := min_le_right _ _
    constructor <;> linarith
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
  rw [Metric.mem_ball,Real.dist_eq] at hy
  have ht : 2*|y-x|/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  unfold b
  rw [min_eq_left (by linarith : 1 ≤ 2-2*|y-x|/r),
    max_eq_right zero_le_one]

variable (B : Band L a c 0)
include B


theorem regular_cover (hc : IsCompact U) (hz : U ⊆ Z L a) (hv : V a L ∉ U) :
    Cut L a c U := by
  refine hc.induction_on (p := Cut L a c) cut_empty (fun _ _ h => cut_mono h)
    (fun _ _ => cut_union) ?_
  intro x hx
  have hl := lt_of_le_of_ne (hz hx).1.2 (fun he => hv (he ▸ hx))
  obtain ⟨J,hJ⟩ := patch_exists B (hz hx) hl
  obtain ⟨s,hs,hs'⟩ := exists_between hJ.1
  obtain ⟨t,ht,ht'⟩ := exists_between hJ.2
  obtain ⟨b,hb,hc,hk,h₁⟩ := bump (show x ∈ Ioo s t from ⟨hs',ht⟩)
  refine ⟨interior {y | b y = 1},mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr h₁),
    b,hb,hc,fun _ h => mem_interior_iff_mem_nhds.mp h,fun f hf hn => ?_⟩
  have h₂ : Localized J (fun y => b y*f y) :=
    ⟨hb.fun_mul hf,s,t,hs,hs'.trans ht,ht',fun y hy => hk y (left_ne_zero_of_mul hy)⟩
  exact h₂.law B (fun y => mul_nonneg (hc y).1 (hn y))

end BoundaryControl.Proof.Endpoint.Distribution
