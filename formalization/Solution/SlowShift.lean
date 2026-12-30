module

public import Solution.LeftPoint

/-! A comparison drift can be strictly positive and have arbitrarily long transit along any interval touching a zero. -/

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


theorem shifted_transit (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hm : m L b = 0) (T : ℝ) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), T < ∫ x, (root b μ x)⁻¹ ∂dx L := by
  let Y := fun μ x => (ENNReal.ofReal (root b μ x))⁻¹
  have hY (μ) : AEMeasurable (Y μ) (dx L) := by
    have hi : ContinuousOn (root b μ) (Icc 0 L) :=
      ((cont_V hb.continuousOn).add continuousOn_const).sqrt
    exact (integrable_dx hi).aemeasurable.ennreal_ofReal.inv
  have hl : tau L b ≤ liminf (fun μ => ∫⁻ x, Y μ x ∂dx L) (𝓝[>] (0:ℝ)) := by
    apply le_trans _ (lintegral_liminf_le' hY)
    apply lintegral_mono
    intro x
    have hc : Continuous (fun μ => Y μ x) := by
      unfold Y root
      exact (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id).sqrt).inv
    dsimp only
    rw [(hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.liminf_eq]
    simp [Y,root_zero]
  rw [tau_top_of_zero hL hb hm] at hl
  filter_upwards [eventually_lt_of_lt_liminf
    ((ENNReal.ofReal_lt_top (r := T)).trans_le hl),self_mem_nhdsWithin]
    with μ hμ (hp : 0 < μ)
  have hn : 0 < m L b + μ := by simpa [hm]
  have he (x) (hx : x ∈ Icc 0 L) := root_pos hb.continuousOn hn hx
  have hi : Integrable (fun x => (root b μ x)⁻¹) (dx L) :=
    integrable_dx ((root_smooth hb hn).continuousOn.inv₀ fun _ hx => (he _ hx).ne')
  have hu : (∫⁻ x, Y μ x ∂dx L) = ENNReal.ofReal (∫ x, (root b μ x)⁻¹ ∂dx L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi
      ((ae_Icc L).mono fun _ hx => (inv_pos.mpr (he _ hx)).le)]
    exact lintegral_congr_ae ((ae_Icc L).mono fun _ hx => (ENNReal.ofReal_inv_of_pos (he _ hx)).symm)
  rw [hu] at hμ
  exact lt_of_not_ge (fun h => hμ.not_ge (ENNReal.ofReal_le_ofReal h))

theorem shift_error (L T : ℝ) (hε : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), μ*T + L*Real.sqrt μ < ε := by
  have hc : Continuous (fun μ => μ*T + L*Real.sqrt μ) := by fun_prop
  exact hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa)

theorem small_shift (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hm : m L b = 0) (T : ℝ) (hε : 0 < ε) :
    ∃ μ a c, Shift L a c b f μ ∧ μ*T + L*Real.sqrt μ < ε ∧ T < tauReal L a := by
  obtain ⟨μ,(hμ : 0 < μ),he,ht⟩ := ((show ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ from self_mem_nhdsWithin).and
    ((shift_error L T hε).and (shifted_transit hL hb hm T))).exists
  obtain ⟨a,c,H⟩ := shift_exists hL hb hf hμ.le (by simpa [hm])
  refine ⟨μ,a,c,H,he,ht.trans_eq ?_⟩
  exact integral_congr_ae ((ae_Icc L).mono fun _ hx => congrArg Inv.inv (H.drift_eq hx).symm)

end BoundaryControl.Proof.Short
