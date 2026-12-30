module

public import Solution.LocalTrace
public import Solution.Separation

/-! Capturing any strict fraction of the transit integral with distinct genuine levels at small viscosity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

open scoped Classical

def positiveDensity (L : ℝ) (a c : ℝ → ℝ) (h x : ℝ) :=
  if 0 < h then density L a c h x else 0

theorem diag_liminf (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a) (hx : x ∈ Ioo 0 L) :
    ENNReal.ofReal |a x|⁻¹ ≤
      liminf (fun h => positiveDensity L a c h x) (𝓝[>] (0:ℝ)) := by
  rw [le_liminf_iff]
  intro r hr
  have hf := (hr.trans ENNReal.ofReal_lt_top).ne
  have hs : r.toReal < (2 * p a x)⁻¹ := by
    rw [p,show 2 * (|a x|/2) = |a x| by ring]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hf).mp hr
  filter_upwards [self_mem_nhdsWithin,diag_local hL ha hc hm hx ENNReal.toReal_nonneg hs]
    with h (hh : 0 < h) hd
  obtain ⟨S,hS⟩ := hd
  rw [positiveDensity,ite_eq_left hh,density,lt_iSup_iff]
  exact ⟨S,(ENNReal.lt_ofReal_iff_toReal_lt hf).mpr hS⟩

theorem trace_lower (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a) :
    ENNReal.ofReal (transit L a) ≤
      liminf (fun h => ∫⁻ x, positiveDensity L a c h x ∂dx L) (𝓝[>] (0:ℝ)) := by
  have he := (drift_sign hL ha.continuousOn).mp hm
  have hx : Integrable (fun x => |a x|⁻¹) (dx L) := integrable_dx
    (ha.continuousOn.abs.inv₀ fun _ hy => (abs_pos.mpr (ne_zero_of_sign he hy)).ne')
  have hq (h : ℝ) : AEMeasurable (positiveDensity L a c h) (dx L) := by
    unfold positiveDensity
    by_cases hh : 0 < h
    · simpa only [ite_eq_left hh] using!
        (density_meas (show Medium L a c h from ⟨hL,ha,hc,hh⟩))
    · simp only [ite_eq_right hh]
      exact aemeasurable_const
  rw [transit, ofReal_integral_eq_lintegral_ofReal hx
    (Eventually.of_forall fun _ => inv_nonneg.mpr (abs_nonneg _))]
  exact (lintegral_mono_ae ((ae_Ioo L).mono fun _ hy => diag_liminf hL ha hc hm hy)).trans
    (lintegral_liminf_le' hq)

theorem exists_mass (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a)
    {t : ℝ} (ht : t < transit L a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ S : Finset (Level L a c h), t < mass S := by
  have htr := transit_pos hL ha.continuousOn ((drift_sign hL ha.continuousOn).mp hm)
  have hs := eventually_lt_of_lt_liminf
    (((ENNReal.ofReal_lt_ofReal_iff htr).mpr ht).trans_le (trace_lower hL ha hc hm))
  filter_upwards [hs,energy_gap hL ha hc (half_lt_self hm),self_mem_nhdsWithin]
    with h hq hg (hh : 0 < h)
  have H : Medium L a c h := ⟨hL,ha,hc,hh⟩
  have he : ∀ i : Level L a c h, 0 < i.energy := fun i => (half_pos hm).trans_le (hg i)
  simp only [positiveDensity,ite_eq_left hh,trace_identity H he,lt_iSup_iff] at hq
  obtain ⟨S,hS⟩ := hq
  exact ⟨S,lt_of_not_ge fun e => hS.not_ge (ENNReal.ofReal_le_ofReal e)⟩

theorem trim_sum {ι : Type} {t δ : ℝ} {f : ι → ℝ} (ht : 0 ≤ t)
    (hf : ∀ i, f i ≤ δ) (S : Finset ι) (hS : t < ∑ i ∈ S, f i) :
    ∃ R : Finset ι, t < ∑ i ∈ R, f i ∧ ∑ i ∈ R, f i ≤ t + δ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show S ≠ ∅ by
      intro he
      rw [he,Finset.sum_empty] at hS
      exact hS.not_ge ht)
    rcases lt_or_ge t (∑ j ∈ S.erase i, f j) with h|h
    · exact ih _ (Finset.erase_ssubset hi) h
    exact ⟨S,hS,(S.sum_erase_add f hi).symm.trans_le (add_le_add h (hf i))⟩

theorem select_levels (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < transit L a) :
    ∃ F : (h : ℝ) → Finset (Level L a c h),
      Tendsto (fun h => mass (F h)) (𝓝[>] (0:ℝ)) (𝓝 t) := by
  let b := m L a / 2
  have hb : 0 < b := half_pos hm
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ R : Finset (Level L a c h),
      t < mass R ∧ mass R ≤ t+h/b := by
    filter_upwards [exists_mass hL ha hc hm ht',energy_gap hL ha hc (half_lt_self hm),
      self_mem_nhdsWithin] with h hS hg (hh : 0 < h)
    obtain ⟨S,hs⟩ := hS
    exact trim_sum ht (f := fun i : Level L a c h => h/i.energy)
      (fun i => div_le_div_of_nonneg_left hh.le hb (hg i)) S hs
  let F (h : ℝ) := if e : ∃ R : Finset (Level L a c h),
      t < mass R ∧ mass R ≤ t+h/b then e.choose else ∅
  have hF : ∀ᶠ h in 𝓝[>] (0:ℝ), t < mass (F h) ∧ mass (F h) ≤ t+h/b := by
    filter_upwards [he] with h hq
    dsimp only [F]
    rw [dite_eq_left hq]
    exact hq.choose_spec
  have hd : Tendsto (fun h : ℝ => t+h/b) (𝓝[>] 0) (𝓝 t) := by
    simpa using! ((continuous_const (y := t)).add (continuous_id.div_const b)).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  exact ⟨F,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (hF.mono fun _ h => h.1.le) (hF.mono fun _ h => h.2)⟩

end BoundaryControl.Proof.Spectrum
