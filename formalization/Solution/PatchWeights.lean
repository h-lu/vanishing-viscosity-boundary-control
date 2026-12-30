module

public import Solution.PatchGap

/-! Uniform separation of the smooth first-order coefficient from the rapidly varying contact weight. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

namespace Patch

variable (J : Patch L a c)


theorem profile_pos (he : E ∈ Icc J.l J.r) : 0 < J.profile E := by
  rw [profile,ratio,Q_zero]
  exact mul_pos (div_pos (Real.sqrt_pos_of_pos (J.kp.trans (J.last he)))
    (Real.sqrt_pos_of_pos (J.kp.trans (J.left he)))) (Real.exp_pos _)

theorem split (h E : ℝ) :
    multiplier L h J.y a c E = J.modulator h E * Real.exp (-J.deficit E/h) := by
  rw [multiplier,modulator,mul_assoc,← Real.exp_add,deficit]
  congr 2
  unfold area2
  ring

variable (B : Band L a c 0)
include B


theorem profile_cont : ContinuousOn J.profile (Icc J.l J.r) := by
  have hs : ContinuousOn J.slope (Icc J.l J.r) := by
    have hd := (J.area B).continuousOn_fderiv_of_isOpen J.ho (by decide)
    exact (hd.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => J.cover _ ht)).clm_apply continuousOn_const
  have hj : ContinuousOn (ratio L 0 J.y a c) (Icc J.l J.r) := by
    apply (continuousOn_const.sub continuousOn_id).sqrt.div
      (continuousOn_id.sub continuousOn_const).sqrt
    intro x hx
    rw [Q_zero]
    exact (Real.sqrt_pos_of_pos (J.kp.trans (J.left hx))).ne'
  exact hj.mul (continuousOn_const.mul hs).rexp

theorem joint (he : E ∈ Icc J.l J.r) :
    Tendsto (fun p : ℝ × ℝ => J.modulator p.1 p.2) ((𝓝[>] 0) ×ˢ 𝓝 E) (𝓝 (J.profile E)) := by
  have hd := horizontal ((J.area B).contDiffAt (J.ho.mem_nhds (J.cover _ he)))
  have hl : Tendsto (fun p : ℝ × ℝ => ratio L p.1 J.y a c p.2)
      ((𝓝[>] 0) ×ˢ 𝓝 E) (𝓝 (ratio L 0 J.y a c E)) := by
    have hp : 0 < E-Q L a c 0 J.y := by rw [Q_zero]; exact J.kp.trans (J.left he)
    have hc : ContinuousAt (fun p : ℝ × ℝ => ratio L p.1 J.y a c p.2) (0,E) := by
      unfold ratio Q at *
      fun_prop (disch := exact (Real.sqrt_pos_of_pos hp).ne')
    exact hc.tendsto.mono_left (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)
  exact hl.mul (hd.const_mul (-2)).rexp

theorem modulator_limit (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc J.l J.r, |J.modulator h t-J.profile t| < ε := by
  apply compact_eventually isCompact_Icc
  intro t ht
  have h₁ := (J.joint B ht).mono_left
    (prod_mono le_rfl (nhdsWithin_le_nhds (s := Icc J.l J.r)))
  have h₂ := ((J.profile_cont B) t ht).tendsto.comp
    (tendsto_snd (f := 𝓝[>] (0:ℝ)))
  have hd := (h₁.sub h₂).abs
  rw [sub_self,abs_zero] at hd
  exact hd.eventually_lt_const hε

theorem uniform_multiplier (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc J.l J.r,
      |multiplier L h J.y a c t - J.profile t*Real.exp (-J.deficit t/h)| ≤ ε := by
  filter_upwards [J.modulator_limit B hε,self_mem_nhdsWithin] with h hm (hh : 0 < h) t ht
  rw [J.split,← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply le_trans _ (hm t ht).le
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (J.gap_nonneg B ht)) hh.le))

end Patch

end BoundaryControl.Proof.Endpoint
