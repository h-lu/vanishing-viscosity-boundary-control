module

public import Solution.SlowShift

/-! Suffix transit and prefix inequalities for the exact drift shift, also at the endpoints. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}


variable {y : ℝ} {g : ℝ → ℝ}

theorem cell_diff (hg : ContinuousOn g (Icc 0 L)) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc x L) :
    (∫ t, g t ∂dx y) - (∫ t, g t ∂dx x) = ∫ t in x..y, g t := by
  rw [integral_dx (hx.1.trans hy.1),integral_dx hx.1,sub_eq_iff_eq_add',eq_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    ((hg.mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hy.1)

theorem tau_part (H : Shift L a c b f μ) (hx : x ∈ Icc 0 L) :
    tauReal L a - tauReal x a = ∫ t, (root (fun y => b (x+y)) μ t)⁻¹ ∂dx (L-x) := by
  have hh := (cont_p H.ha.continuousOn).inv₀ fun _ ht => (p_pos (Or.inl H.pos) ht).ne'
  rw [tauReal,tauReal,cell_diff (g := fun t => (p a t)⁻¹) hh hx (right_mem_Icc.mpr hx.2),
    integral_dx (sub_nonneg.mpr hx.2)]
  have he (t : ℝ) : root (fun y => b (x+y)) μ t = root b μ (x+t) := rfl
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left (fun t => (root b μ t)⁻¹),add_zero,add_sub_cancel]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.2]
  exact fun t ht => congrArg Inv.inv (H.drift_eq ⟨hx.1.trans ht.1,ht.2⟩)

theorem suffix_shift (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hx : x ∈ Ico 0 L) (hz : b x = 0)
    (T : ℝ) (hε : 0 < ε) :
    ∃ μ a c, Shift L a c b f μ ∧ μ*T + L*Real.sqrt μ < ε ∧
      T + tauReal x a < tauReal L a := by
  let g := fun t => b (x+t)
  have hp := sub_pos.mpr hx.2
  have hg : ContDiffOn ℝ ∞ g (Icc 0 (L-x)) :=
    hb.comp (contDiffOn_const.add contDiffOn_id) (fun t ht => by
      exact ⟨add_nonneg hx.1 ht.1,by linarith [ht.2]⟩)
  have hm : m (L-x) g = 0 :=
    (m_zero_iff hp hg.continuousOn).mpr ⟨0,left_mem_Icc.mpr hp.le,by simp [g,hz]⟩
  obtain ⟨μ,(hμ : 0 < μ),he,ht⟩ := ((show ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ from self_mem_nhdsWithin).and
    ((shift_error L T hε).and (shifted_transit hp hg hm T))).exists
  obtain ⟨a,c,H⟩ := shift_exists hL hb hf hμ.le (add_pos_of_nonneg_of_pos
    (m_nonneg hL hb.continuousOn) hμ)
  refine ⟨μ,a,c,H,he,?_⟩
  rw [← lt_sub_iff_add_lt,tau_part H (Ico_subset_Icc_self hx)]
  exact ht

theorem tau_nonneg (x : ℝ) (a : ℝ → ℝ) : 0 ≤ tauReal x a :=
  integral_nonneg (fun _ => inv_nonneg.mpr (p_nonneg _ _))

end BoundaryControl.Proof.Short
