module

public import Solution.ContactVariation

/-! Fatou's lemma at a contact below the terminal potential and integrability of the inverse momentum. -/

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


theorem past (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (he : m L a ≤ E)
    (hb : b = lastAllowed L a E) (hx : x ∈ Ioc b L) : E < V a x := by
  have hs := allowed_greatest hL ha he
  rw [← hb] at hs
  exact lt_of_not_ge fun h =>
    hx.1.not_ge (hs.2 ⟨⟨hs.1.1.1.trans hx.1.le,hx.2⟩,h⟩)

theorem star_pos (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) :
    0 < starTime L a :=
  (tauReal_pos hL ha ((drift_sign hL ha).mp hm)).trans (tauReal_lt_star hL ha hm)

theorem contact_integral (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (he : E ∈ Z L a) (hv : E < V a L) (hb : b = lastAllowed L a E) :
    IntegrableOn (travel a E) (Ioo b L) ∧
    (∫ x in Ioo b L, travel a E x) ≤ starTime L a := by
  have hs := allowed_greatest hL ha he.1.1
  rw [← hb] at hs
  have hp := hm.trans_le he.1.1
  let μ : Measure ℝ := volume.restrict (Ioo b L)
  have ht : ContinuousOn (travel a E) (Ioo b L) := by
    have hc := (cont_V ha).mono ((Ioo_subset_Icc_self).trans
      (Icc_subset_Icc_left hs.1.1.1))
    have hx (x : ℝ) (h : x ∈ Ioo b L) := past hL ha he.1.1 hb (Ioo_subset_Ioc_self h)
    exact (continuousOn_const.div (continuousOn_const.mul (hc.add continuousOn_const).sqrt)
      (fun x h => (mul_pos (by norm_num) (Real.sqrt_pos_of_pos
        (add_pos (hp.trans (hx x h)) hp))).ne')).add
      (continuousOn_const.div (hc.sub continuousOn_const).sqrt (fun x h =>
        (Real.sqrt_pos_of_pos (sub_pos.mpr (hx x h))).ne'))
  let D (t x : ℝ) := (phase a t x - phase a E x)/(t-E)
  have hi (t : ℝ) : Integrable (D t) μ := by
    have hc := (((phase_cont ha t).sub (phase_cont ha E)).div_const (t-E))
    exact (integrable_dx hc).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1.1.1) le_rfl)
  have hl : (∫⁻ x, ENNReal.ofReal (travel a E x) ∂μ) ≤ ENNReal.ofReal (starTime L a) := by
    let f := fun t x => ENNReal.ofReal (D t x)
    have hf (t : ℝ) : AEMeasurable (f t) μ :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi t).aemeasurable
    refine le_trans ?_ ((lintegral_liminf_le' (u := 𝓝[>] E) hf).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := b) (b := L))]
        with x hx
      have hd := ((hasDerivAt_iff_tendsto_slope.mp
        (travel_deriv hp (past hL ha he.1.1 hb (Ioo_subset_Ioc_self hx)))).mono_left
          (nhdsGT_le_nhdsNE E))
      have hj : Tendsto (fun t => D t x) (𝓝[>] E) (𝓝 (travel a E x)) :=
        hd.congr' (Eventually.of_forall fun _ => slope_def_field _ _ _)
      exact (ENNReal.tendsto_ofReal hj).liminf_eq.ge
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT hv] with t ht
    have hz : 0 ≤ᵐ[μ] D t := Eventually.of_forall fun _ =>
      div_nonneg (sub_nonneg.mpr (phase_mono _ _ ht.1.le)) (sub_nonneg.mpr ht.1.le)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi t) hz]
    apply ENNReal.ofReal_le_ofReal
    unfold D μ
    rw [integral_div,div_le_iff₀ (sub_pos.mpr ht.1)]
    exact variation_estimate hL ha hm he hb ht.1.le ht.2
  have hn : 0 ≤ᵐ[μ] travel a E := Eventually.of_forall (travel_nonneg a E)
  have hi' := (lintegral_ofReal_ne_top_iff_integrable (ht.aestronglyMeasurable
    measurableSet_Ioo) hn).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl)
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn] at hl
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff (star_pos hL ha hm).le).mp hl⟩

end BoundaryControl.Proof.Endpoint
