module

public import Solution.FinitePhase

/-! Uniform estimates of finite logarithmic products from the diagonal trace bounds on a compact interval of shifts. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


namespace Below

variable (B : Band L a c (-D)) (hh : 0 < h)
    (hb : ∀ t ∈ Icc 0 L, Band.gap L a (-D) ≤ Q L a c h t + -D)

include B hh hb

theorem above (i : Level L a c h) : D < i.energy := by
  linarith [B.gap_energy hh hb (le_refl (-D)) i]

theorem slope_upper (S : Finset (Level L a c h)) (ht : t ∈ Icc 0 D) :
    finiteSpeed S t ≤ (1+h*B.C)*speed L a t := by
  rw [speed,mul_add]
  exact add_le_add (B.weight_upper hh hb S (by linarith [ht.1,ht.2]))
    (B.weight_upper hh hb S (by linarith [ht.2]))

theorem slope_mono {U : Finset (Level L a c h)} (hs : S ⊆ U) (ht : t ∈ Icc 0 D) :
    finiteSpeed S t ≤ finiteSpeed U t := by
  exact add_le_add (weight_mono S hs hh (B.gap_energy hh hb (by linarith [ht.1,ht.2])))
    (weight_mono S hs hh (B.gap_energy hh hb (by linarith [ht.2])))

theorem phase_lower (hd : 0 < d) (hD : d ≤ D) :
    ∃ S : Finset (Level L a c h),
      phase L a d - d * (h*(2*B.A+1)) ≤ logProduct S d := by
  classical
  let U := fun S : Finset (Level L a c h) =>
    {t : Icc (0:ℝ) d | speed L a t - h*(2*B.A+1) < finiteSpeed S t}
  have hd' : d < m L a := by linarith [B.low]
  have hc := speed_cont B.hL B.ha.continuousOn hd'
  have hg (S : Finset (Level L a c h)) (i : Level L a c h) (_ : i ∈ S) : d < i.energy :=
    hD.trans_lt (above B hh hb i)
  have ho (S) : IsOpen (U S) :=
    isOpen_lt (hc.sub continuousOn_const).domRestrict
      (finiteSpeed_cont (hg S)).domRestrict
  have hcover : (univ : Set (Icc (0:ℝ) d)) ⊆ ⋃ S, U S := by
    intro t _
    have hx := t.property
    have hp : -D ≤ (t:ℝ) := by linarith [hx.1]
    have hn : -D ≤ -(t:ℝ) := by linarith [hx.2]
    obtain ⟨S,hS⟩ := B.weight_lower hh (B.gap_energy hh hb hp) hp
    obtain ⟨R,hR⟩ := B.weight_lower hh (B.gap_energy hh hb hn) hn
    have he := hS.trans (weight_mono S (Finset.subset_union_left (s₂ := R)) hh
      (B.gap_energy hh hb hp))
    have hf := hR.trans (weight_mono R (Finset.subset_union_right (s₁ := S)) hh
      (B.gap_energy hh hb hn))
    apply mem_iUnion.mpr
    refine ⟨S ∪ R,?_⟩
    change speed L a t - h*(2*B.A+1) < finiteSpeed (S ∪ R) t
    unfold speed finiteSpeed
    linarith
  have hm : Monotone U := by
    intro S R hs t ht
    exact lt_of_lt_of_le ht (slope_mono B hh hb hs (Icc_subset_Icc_right hD t.property))
  obtain ⟨S,hS⟩ := isCompact_univ.elim_directed_cover U ho hcover hm.directed_le
  refine ⟨S,?_⟩
  have hi : IntervalIntegrable (speed L a) volume 0 d := hc.intervalIntegrable_of_Icc hd.le
  have hv : (∫ t in (0:ℝ)..d, speed L a t - h*(2*B.A+1)) ≤
      ∫ t in (0:ℝ)..d, finiteSpeed S t :=
    intervalIntegral.integral_mono_on hd.le (hi.sub intervalIntegrable_const)
      ((finiteSpeed_cont (hg S)).intervalIntegrable_of_Icc hd.le)
      (fun t ht => (show speed L a t - h*(2*B.A+1) < finiteSpeed S t from
        hS (mem_univ (⟨t,ht⟩ : Icc (0:ℝ) d))).le)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    finiteSpeed_integral le_rfl hd.le (hg S),logProduct_zero,sub_zero] at hv
  exact hv

end Below

theorem phase_estimates (B : Band L a c 0) (hd : d ∈ Ioo 0 (m L a)) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ S : Finset (Level L a c h), logProduct S d ≤ phase L a d + ε) ∧
      (∃ S : Finset (Level L a c h), phase L a d - ε ≤ logProduct S d) := by
  obtain ⟨b⟩ := exists_band B.hL B.ha B.hc (δ := -d) (by linarith [hd.2])
  have h₁ : ∀ᶠ h in 𝓝[>] (0:ℝ), (1+h*b.C)*phase L a d < phase L a d + ε :=
    ((continuous_const.add (continuous_id.mul continuous_const)).mul
      continuous_const).continuousWithinAt (gt_mem_nhds (by simpa using hε))
  have h₂ : ∀ᶠ h in 𝓝[>] (0:ℝ), d*(h*(2*b.A+1)) < ε :=
    (continuous_const.mul (continuous_id.mul continuous_const)).continuousWithinAt
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin,b.eventually_gap,h₁,h₂] with h
    (hh : 0 < h) hg hu hl
  obtain ⟨S,hS⟩ := Below.phase_lower b hh hg hd.1 le_rfl
  exact ⟨fun R => (phase_upper b hh hg hd.1 le_rfl R).trans hu.le,S,
    (sub_le_sub_left hl.le _).trans hS⟩

end BoundaryControl.Proof.Spectrum.Forward
