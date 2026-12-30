module

public import Solution.Drift
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Extrema of the last-interval action. We maximize over the compact set of allowed (point, energy) pairs to retain the correct value at every jump. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L E T : ℝ} {a : ℝ → ℝ}

theorem allowed_greatest (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hE : m L a ≤ E) :
    IsGreatest {x ∈ Icc 0 L | V a x ≤ E} (lastAllowed L a E) := by
  obtain ⟨x, hx, he⟩ := m_attained hL ha
  have hK : IsCompact {x ∈ Icc 0 L | V a x ≤ E} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (cont_V ha) continuousOn_const) (fun _ h => h.1)
  exact ⟨hK.sSup_mem ⟨x, hx, he.trans_le hE⟩, fun _ hy => le_csSup hK.bddAbove hy⟩

theorem cont_A (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) :
    Continuous (A L a) := by
  let W := IccExtend hL.le (fun x => V a x)
  have hw : Continuous W := continuous_IccExtend_iff.mpr (cont_V ha).domRestrict
  have hc : Continuous (Function.uncurry (fun E x => Real.sqrt (W x + E))) :=
    ((hw.comp continuous_snd).add continuous_fst).sqrt
  refine (continuous_parametric_integral_of_continuous (μ := volume) hc
    (isCompact_Icc (a := (0 : ℝ)) (b := L))).congr ?_
  intro E
  rw [integral_Icc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with x hx
  rw [show W x = V a x from IccExtend_of_mem hL.le _ hx]

/-- Optimize also over the candidate for the start of the final interval. -/
def allowedPairs (L : ℝ) (a : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z ∈ Icc 0 L ×ˢ Icc (m L a) (V a L) | V a z.1 ≤ z.2}

def pairAction (L : ℝ) (a : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  P L a + A L a z.2 - 2 * ∫ x in z.1..L, Real.sqrt (V a x - z.2)

theorem allowed_compact (ha : ContinuousOn a (Icc 0 L)) :
    IsCompact (allowedPairs L a) := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ (fun _ h => h.1)
  exact (isClosed_Icc.prod isClosed_Icc).isClosed_le
    ((cont_V ha).comp continuous_fst.continuousOn (fun _ h => h.1))
    continuous_snd.continuousOn

theorem allowed_nonempty (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) :
    (allowedPairs L a).Nonempty :=
  ⟨(L, V a L), ⟨right_mem_Icc.mpr hL.le, m_le ha (right_mem_Icc.mpr hL.le), le_rfl⟩, le_rfl⟩

theorem cont_pairAction (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) :
    ContinuousOn (pairAction L a) (allowedPairs L a) := by
  let W := IccExtend hL.le (fun x => V a x)
  have hw : Continuous W := continuous_IccExtend_iff.mpr (cont_V ha).domRestrict
  have hc : Continuous (Function.uncurry (fun (z : ℝ × ℝ) x => Real.sqrt (W x - z.2))) :=
    ((hw.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).sqrt
  have hd := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := L) hc continuous_fst
  have he : Continuous fun z : ℝ × ℝ =>
      P L a + A L a z.2 - 2 * (-(∫ x in L..z.1, Real.sqrt (W x - z.2))) :=
    (continuous_const.add ((cont_A hL ha).comp continuous_snd)).sub
      (continuous_const.mul hd.neg)
  apply he.continuousOn.congr
  intro z hz
  dsimp only [pairAction]
  rw [← intervalIntegral.integral_symm]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hz.1.1.2]
  intro x hx
  have hx' : x ∈ Icc 0 L := ⟨hz.1.1.1.trans hx.1, hx.2⟩
  dsimp only
  rw [show W x = V a x from IccExtend_of_mem hL.le _ hx']

theorem allowed_last (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hE : E ∈ Icc (m L a) (V a L)) :
    (lastAllowed L a E, E) ∈ allowedPairs L a := by
  have hb := (allowed_greatest hL ha hE.1).1
  exact ⟨⟨hb.1, hE⟩, hb.2⟩

theorem pairAction_last (L : ℝ) (a : ℝ → ℝ) (E : ℝ) :
    pairAction L a (lastAllowed L a E, E) = G L a E := rfl

theorem pairAction_le (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    {z : ℝ × ℝ} (hz : z ∈ allowedPairs L a) : pairAction L a z ≤ G L a z.2 := by
  have hb := allowed_greatest hL ha hz.1.2.1
  have hx : z.1 ≤ lastAllowed L a z.2 := hb.2 ⟨hz.1.1, hz.2⟩
  unfold pairAction G d
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine intervalIntegral.integral_mono_interval hx hb.1.1.2 le_rfl
    (Eventually.of_forall fun x => Real.sqrt_nonneg _) ?_
  exact ContinuousOn.intervalIntegrable_of_Icc hz.1.1.2
    (((cont_V ha).sub continuousOn_const).sqrt.mono (Icc_subset_Icc hz.1.1.1 le_rfl))

/-- Attainment for an increasing function of G, with explicit dependence on E. -/
private theorem attained (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (f : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun z => f z.2 (pairAction L a z)) (allowedPairs L a))
    (hm : ∀ E ∈ Icc (m L a) (V a L), Monotone (f E)) :
    ∃ e ∈ Icc (m L a) (V a L), ∀ E ∈ Icc (m L a) (V a L), f E (G L a E) ≤ f e (G L a e) := by
  obtain ⟨z, hz, hmax⟩ := (allowed_compact ha).exists_isMaxOn (allowed_nonempty hL ha) hc
  refine ⟨z.2, hz.1.2, fun E hE => ?_⟩
  exact ((show f E (G L a E) ≤ f z.2 (pairAction L a z) from
    hmax (allowed_last hL ha hE))).trans (hm _ hz.1.2 (pairAction_le hL ha hz))

/-- The maximum in (1.5) exists, including m = v. -/
theorem star_greatest (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) :
    IsGreatest (timeValues L a) (starTime L a) := by
  obtain ⟨e, he, hmax⟩ := attained hL ha (fun E r => r / E)
    ((cont_pairAction hL ha).div continuous_snd.continuousOn
      fun z hz => (hm.trans_le hz.1.2.1).ne')
    (fun E hE _ _ h => div_le_div_of_nonneg_right h (hm.trans_le hE.1).le)
  have h : IsGreatest (timeValues L a) (G L a e / e) := by
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    exact hmax E hE
  rwa [starTime, h.csSup_eq]

theorem G_le_star (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (hE : E ∈ Icc (m L a) (V a L)) : G L a E ≤ starTime L a * E :=
  (div_le_iff₀ (hm.trans_le hE.1)).mp ((star_greatest hL ha hm).2 ⟨E, hE, rfl⟩)

theorem Z_nonempty (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) :
    (Z L a).Nonempty := by
  obtain ⟨e, he, heq⟩ := (star_greatest hL ha hm).1
  exact ⟨e, he, (div_eq_iff (hm.trans_le he.1).ne').mp heq⟩

/-- The maximizing set is a compact projection. This needs no continuity
of lastAllowed through merging sublevel components. -/
theorem Z_compact (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) :
    IsCompact (Z L a) := by
  let S := {z ∈ allowedPairs L a | starTime L a * z.2 ≤ pairAction L a z}
  have hK : IsCompact S :=
    (allowed_compact ha).of_isClosed_subset
      ((allowed_compact ha).isClosed.isClosed_le
        (continuousOn_const.mul continuous_snd.continuousOn) (cont_pairAction hL ha))
      fun _ hz => hz.1
  have he : Z L a = Prod.snd '' S := by
    ext E
    constructor
    · rintro ⟨hE, he⟩
      exact ⟨(lastAllowed L a E, E), ⟨allowed_last hL ha hE, he.ge⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨hz.1.2, le_antisymm (G_le_star hL ha hm hz.1.2)
        (h.trans (pairAction_le hL ha hz))⟩
  rw [he]
  exact hK.image continuous_snd

/-- The range in the long-time negative-drift variational formula (5.9). -/
def reverseValues (L : ℝ) (a : ℝ → ℝ) (T : ℝ) : Set ℝ :=
  (fun E => G L a E - T * E) '' Icc (m L a) (V a L)

def reverseRate (L : ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ := sSup (reverseValues L a T)

theorem reverse_greatest (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (T : ℝ) :
    IsGreatest (reverseValues L a T) (reverseRate L a T) := by
  obtain ⟨e, he, hmax⟩ := attained hL ha (fun E r => r - T * E)
    ((cont_pairAction hL ha).sub (continuousOn_const.mul continuous_snd.continuousOn))
    (fun _ _ _ _ h => sub_le_sub_right h _)
  have h : IsGreatest (reverseValues L a T) (G L a e - T * e) := by
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    exact hmax E hE
  rwa [reverseRate, h.csSup_eq]

theorem reverse_zero (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) :
    reverseRate L a (starTime L a) = 0 := by
  obtain ⟨e, he, heq⟩ := Z_nonempty hL ha hm
  have hg := reverse_greatest hL ha (starTime L a)
  obtain ⟨u, hu, hu'⟩ := hg.1
  exact le_antisymm (hu' ▸ sub_nonpos.mpr (G_le_star hL ha hm hu))
    (hg.2 ⟨e, he, sub_eq_zero.mpr heq⟩)

theorem reverse_antitone (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) :
    StrictAnti (reverseRate L a) := by
  intro t u htu
  obtain ⟨e, he, heq⟩ := (reverse_greatest hL ha u).1
  calc
    _ = G L a e - u * e := heq.symm
    _ < G L a e - t * e := sub_lt_sub_left (mul_lt_mul_of_pos_right htu (hm.trans_le he.1)) _
    _ ≤ _ := (reverse_greatest hL ha t).2 ⟨e, he, rfl⟩

end BoundaryControl.Proof
