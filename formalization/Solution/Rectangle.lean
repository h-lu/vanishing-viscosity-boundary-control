module

public import Solution.Gauge
public import Mathlib.MeasureTheory.Integral.Prod

/-! Lebesgue integration on a closed test rectangle with the original open-interval measures. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


abbrev Plane := ℝ × ℝ
abbrev ScalarField := Plane → ℝ

def box (L T : ℝ) : Set Plane := Icc 0 T ×ˢ Icc 0 L

abbrev area (L T : ℝ) : Measure Plane := (dx T).prod (dx L)
abbrev Space (L T : ℝ) := Lp ℝ 2 (area L T)

variable {L T U : ℝ} {f : ScalarField}

theorem box_mono (h : U ≤ T) : box L U ⊆ box L T :=
  fun _ hz => ⟨Icc_subset_Icc le_rfl h hz.1, hz.2⟩

theorem box_compact (L T : ℝ) : IsCompact (box L T) := isCompact_Icc.prod isCompact_Icc

theorem ae_box (L T : ℝ) : ∀ᵐ z ∂area L T, z ∈ box L T :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_Icc T)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_Icc L))

theorem ae_inside (L T : ℝ) : ∀ᵐ z ∂area L T, z.1 ∈ Ioo 0 T ∧ z.2 ∈ Ioo 0 L :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_Ioo T)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_Ioo L))

theorem integrable_area (hf : ContinuousOn f (box L T)) :
    Integrable f (area L T) := by
  unfold area dx
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (box_compact L T)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem memLp_area (hf : ContinuousOn f (box L T)) :
    MemLp f 2 (area L T) :=
  (memLp_two_iff_integrable_sq (integrable_area hf).aestronglyMeasurable).mpr
    (integrable_area (hf.pow 2))

theorem dx_mono (h : U ≤ T) : dx U ≤ dx T :=
  Measure.restrict_mono (Ioo_subset_Ioo le_rfl h) le_rfl

theorem area_mono (h : U ≤ T) : area L U ≤ area L T := by
  unfold area dx
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact Measure.restrict_mono (Set.prod_mono (Ioo_subset_Ioo le_rfl h) Subset.rfl) le_rfl

theorem int_const_dx (hL : 0 ≤ L) (c : ℝ) : (∫ _x, c ∂dx L) = L * c := by
  rw [integral_dx hL, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem time_cont (hf : ContinuousOn f (box L T)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    ContinuousOn (fun t => f (t,x)) (Icc 0 T) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht, hx⟩

theorem space_cont (hf : ContinuousOn f (box L T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x => f (t,x)) (Icc 0 L) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx => ⟨ht, hx⟩

theorem x_cont {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 L)) :
    ContinuousOn (fun z : Plane => a z.2) (box L T) :=
  ha.comp continuous_snd.continuousOn fun _ hz => hz.2

theorem t_cont {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun z : Plane => a z.1) (box L T) :=
  ha.comp continuous_fst.continuousOn fun _ hz => hz.1

theorem ftc_time (hT : 0 < T) {P Pt : ScalarField}
    (hp : ContinuousOn P (box L T)) (hpt : ContinuousOn Pt (box L T))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun s => P (s,x)) (Pt (t,x)) t) :
    (∫ z, Pt z ∂area L T) = ∫ x, (P (T,x) - P (0,x)) ∂dx L := by
  rw [integral_prod_symm _ (integrable_area hpt)]
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with x hx
  rw [integral_dx hT.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le (time_cont hp hx)
    (fun t ht => hd t ht x hx) ((time_cont hpt hx).intervalIntegrable_of_Icc hT.le)

theorem ftc_space (hL : 0 < L) {Q Qx : ScalarField}
    (hq : ContinuousOn Q (box L T)) (hqx : ContinuousOn Qx (box L T))
    (hd : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (fun r => Q (t,r)) (Qx (t,x)) x) :
    (∫ z, Qx z ∂area L T) = ∫ t, (Q (t,L) - Q (t,0)) ∂dx T := by
  rw [integral_prod _ (integrable_area hqx)]
  apply integral_congr_ae
  filter_upwards [ae_Icc T] with t ht
  rw [integral_dx hL.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le (space_cont hq ht)
    (hd t ht) ((space_cont hqx ht).intervalIntegrable_of_Icc hL.le)

end BoundaryControl.Proof
