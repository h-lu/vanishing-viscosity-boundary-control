module

public import Solution.ThreeIntervals

/-! Selection of a near-bottom pole and of a finite product omitting one specified level. -/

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


theorem edge_pole (B : Band L a c 0) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ i : Level L a c h, |i.energy - m L a| < ε := by
  have he := left_mem_Icc.mpr (m_le B.ha.continuousOn (right_mem_Icc.mpr B.hL.le))
  filter_upwards [edge_level B he hε hε] with h hh
  obtain ⟨i,hi,_⟩ := hh
  exact ⟨i,hi⟩

theorem logRatio_bound (hd : 0 < d) (hD : d < D) (he : D ≤ E) :
    logRatio E d ≤ logRatio D d := by
  have h₁ := hd.trans hD
  have h₂ := h₁.trans_le he
  have hp := sub_pos.mpr hD
  have hq := sub_pos.mpr (hD.trans_le he)
  unfold logRatio
  rw [← Real.log_div (by positivity) hq.ne',← Real.log_div (by positivity) hp.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hq hp]
  linarith only [mul_le_mul_of_nonneg_right he hd.le]

theorem omit_one (B : Band L a c 0) (hd : d ∈ Ioo 0 (m L a)) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h, ∃ S : Finset (Level L a c h),
      i ∉ S ∧ phase L a d - ε ≤ logProduct S d := by
  obtain ⟨D,hD,hD'⟩ := exists_between hd.2
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), h*logRatio D d < ε/2 :=
    (continuous_id.mul continuous_const).continuousWithinAt
      (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [phase_estimates B hd (half_pos hε),hu,
    energy_gap B.hL B.ha B.hc hD',self_mem_nhdsWithin] with h hp hh' hg (hh : 0 < h) i
  obtain ⟨S,hS⟩ := hp.2
  by_cases hi : i ∈ S
  · refine ⟨S.erase i,Finset.notMem_erase _ _,?_⟩
    have he : logProduct S d = h*logRatio i.energy d+logProduct (S.erase i) d := by
      rw [logProduct,logProduct,← Finset.add_sum_erase S _ hi,mul_add]
    linarith [mul_le_mul_of_nonneg_left (logRatio_bound hd.1 hD (hg i)) hh.le]
  exact ⟨S,hi,by linarith⟩

theorem phase_pos (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : d ∈ Ioo 0 (m L a)) :
    0 < phase L a d := by
  have hp := tauReal_pos hL ha ((drift_sign hL ha).mp (hd.1.trans hd.2))
  rw [← speed_zero] at hp
  exact intervalIntegral.integral_pos hd.1 (speed_cont hL ha hd.2)
    (fun _ _ => speed_nonneg _ _ _) ⟨0,left_mem_Icc.mpr hd.1.le,hp⟩

end BoundaryControl.Proof.Spectrum.Forward
