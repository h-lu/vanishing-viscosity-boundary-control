module

public import Solution.InteriorLower

/-! Removing a fixed small spectral interval near the minimum, with a uniform bound on the lost logarithm. -/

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

namespace Endpoint

variable {ρ α b : ℝ}


theorem trim_bound (hh : 0 < h) (hd : 0 < d) (hb : d < b) (he : ∀ j ∈ S, b ≤ j.energy)
    (hρ : 0 < ρ) (hg : ∀ j ∈ S, m L a-ρ < j.energy) :
    logProduct S d - logProduct (S.filter fun j => m L a+ρ < j.energy) d ≤
      2*ρ*logRatio b d * weight S (-(m L a-ρ)) := by
  rw [logProduct,logProduct,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hp : 0 < j.energy + -(m L a-ρ) := by linarith [hg _ hj]
  have hq := logRatio_nonneg hd.le hb
  split
  · rw [sub_self]; positivity
  next hj' =>
    rw [mul_zero,sub_zero]
    apply (mul_le_mul_of_nonneg_left (logRatio_bound hd hb (he _ hj)) hh.le).trans
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have hv : j.energy+ -(m L a-ρ) ≤ 2*ρ := by linarith
    linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hh.le hq)]

theorem slope_below (B : Band L a c 0) (ht : tauReal L a < T)
    (hs : ∀ w ∈ Ioo 0 (m L a), speed L a w ≤ T) (hD : D ∈ Ioo 0 (m L a)) (hu : T < u) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h), ∀ w ∈ Icc 0 D, finiteSpeed S w ≤ u := by
  obtain ⟨b⟩ := exists_band B.hL B.ha B.hc (δ := -D) (by linarith [hD.2])
  have h₁ : ∀ᶠ h in 𝓝[>] (0:ℝ), (1+h*b.C)*T < u :=
    ((continuous_const.add (continuous_id.mul continuous_const)).mul
      continuous_const).continuousWithinAt (gt_mem_nhds (by simpa using hu))
  filter_upwards [self_mem_nhdsWithin,b.eventually_gap,h₁] with h (hh : 0 < h) hg hc S w hw
  have hw' : speed L a w ≤ T := by
    rcases hw.1.eq_or_lt with e|e
    · rw [← e,speed_zero]; exact ht.le
    exact hs w ⟨e,hw.2.trans_lt hD.2⟩
  apply (Below.slope_upper b hh hg S hw).trans
  have hp : 0 ≤ 1+h*b.C := by
    have := b.cpos
    positivity
  exact (mul_le_mul_of_nonneg_left hw' hp).trans hc.le

theorem trim (B : Band L a c 0) (ht : tauReal L a < T)
    (hs : ∀ w ∈ Ioo 0 (m L a), speed L a w ≤ T) (hd : d ∈ Ioo 0 (m L a)) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ S : Finset (Level L a c h),
      (∀ j ∈ S, m L a+ρ < j.energy) ∧ phase L a d-ε ≤ logProduct S d := by
  obtain ⟨b,hb,hb'⟩ := exists_between hd.2
  have hu : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 2*ρ*logRatio b d*(T+1) < ε/2 :=
    (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const).continuousWithinAt
      (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨ρ,(hρ : 0 < ρ),hρ',hρ''⟩ := (show ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      0 < ρ ∧ ρ < m L a ∧ 2*ρ*logRatio b d*(T+1) < ε/2 from
    (show ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ from self_mem_nhdsWithin).and (((eventually_lt_nhds B.m_pos).filter_mono nhdsWithin_le_nhds).and hu)).exists
  have hD : m L a-ρ ∈ Ioo 0 (m L a) := ⟨by linarith,by linarith⟩
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [self_mem_nhdsWithin,energy_gap B.hL B.ha B.hc hb',
    energy_gap B.hL B.ha B.hc (show m L a-ρ/2 < m L a by linarith),
    slope_below B ht hs hD (lt_add_one T),phase_estimates B hd (half_pos hε)]
    with h (hh : 0 < h) he hg hw hp
  obtain ⟨S,hS⟩ := hp.2
  have ha (j : Level L a c h) (_ : j ∈ S) : m L a-ρ < j.energy := by linarith [hg j]
  refine ⟨S.filter fun j => m L a+ρ < j.energy,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  have hW : weight S (-(m L a-ρ)) ≤ T+1 := by
    apply le_trans _ (hw S _ (right_mem_Icc.mpr hD.1.le))
    apply le_add_of_nonneg_left
    exact Finset.sum_nonneg (fun j hj => div_nonneg hh.le (by linarith [hD.1,ha _ hj]))
  have hx := (trim_bound hh hd.1 hb (fun j _ => he j) hρ ha).trans
    (mul_le_mul_of_nonneg_left hW (mul_nonneg (by positivity) (logRatio_nonneg hd.1.le hb)))
  linarith

end Endpoint


end BoundaryControl.Proof.Spectrum.Forward
