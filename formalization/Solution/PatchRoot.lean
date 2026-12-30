module

public import Solution.ContactPatch

/-! The unperturbed last root and the unique perturbed last root throughout an energy patch. -/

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


theorem yz_sub : Icc J.y J.z ⊆ Icc 0 L := Icc_subset_Icc J.hy.le J.hz.le
theorem y_mem : J.y ∈ Ioo 0 L := ⟨J.hy,J.yz.trans J.hz⟩
theorem z_mem : J.z ∈ Ioo 0 L := ⟨J.hy.trans J.yz,J.hz⟩

theorem zone_eventually :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ E ∈ Icc J.l J.r, (h,E) ∈ J.U := by
  apply compact_eventually isCompact_Icc
  intro E he
  have hs := J.ho.mem_nhds (J.cover E he)
  rw [nhds_prod_eq] at hs
  exact (show ∀ᶠ p in 𝓝 (0:ℝ) ×ˢ 𝓝 E, p ∈ J.U from hs).filter_mono
    (prod_mono le_rfl nhdsWithin_le_nhds)

theorem bounds (hp : (h,E) ∈ J.U) :
    J.k < E-Q L a c h J.y ∧
    (∀ x ∈ Icc J.y J.z, J.k < D L (Q L a c h) x) ∧
    (∀ x ∈ Icc J.z L, J.k < Q L a c h x-E) :=
  ⟨(J.zone _ hp).left,(J.zone _ hp).slope,(J.zone _ hp).right⟩

theorem range (he : E ∈ Icc J.l J.r) : E ∈ Ioo (m L a) (V a L) :=
  (J.zone _ (J.cover E he)).range

theorem left (he : E ∈ Icc J.l J.r) : J.k < E-V a J.y := by
  simpa only [Q_zero] using (J.bounds (J.cover _ he)).1

theorem last (he : E ∈ Icc J.l J.r) : J.k < V a L-E := by
  simpa only [Q_zero] using (J.bounds (J.cover _ he)).2.2 L (right_mem_Icc.mpr J.hz.le)

variable (B : Band L a c 0)
include B


theorem area : ContDiffOn ℝ 2 (area2 L J.y a c) J.U :=
  area_smooth B J.ho J.hy.le J.hz.le J.yz.le
    (fun _ ht _ hx => J.kp.trans ((J.zone _ ht).slope _ hx))
    (fun _ ht => sub_pos.mp (J.kp.trans (J.zone _ ht).left))
    (fun _ ht _ hx => sub_pos.mp (J.kp.trans ((J.zone _ ht).right _ hx)))

theorem branch (hp : (h,E) ∈ J.U) :
    ∃ b ∈ Ioo J.y J.z, Q L a c h b = E ∧
      (∀ x ∈ Icc J.y J.z, ∃ d, J.k < d ∧
        Q L a c h x-E = d*(x-b) ∧ ∃ t ∈ Icc J.y J.z, d = D L (Q L a c h) t) := by
  obtain ⟨hl,hs,hr⟩ := J.bounds hp
  have hc := q_smooth B h
  have hy := sub_pos.mp (J.kp.trans hl)
  have hz := sub_pos.mp (J.kp.trans (hr J.z (left_mem_Icc.mpr J.hz.le)))
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc J.yz.le (hc.continuousOn.mono J.yz_sub)
    (show E ∈ Icc _ _ from ⟨hy.le,hz.le⟩)
  refine ⟨b,⟨lt_of_le_of_ne hb.1 (fun h => hy.ne (h.symm ▸ he)),
    lt_of_le_of_ne hb.2 (fun h => hz.ne (h ▸ he.symm))⟩,he,fun x hx => ?_⟩
  obtain ⟨t,ht,h⟩ := mvt hc (J.yz_sub hb) (J.yz_sub hx)
  have hj := uIcc_subset_Icc hb hx ht
  rw [he] at h
  exact ⟨_,hs t hj,h,t,hj,rfl⟩

theorem barrier_last (he : E ∈ Icc J.l J.r) :
    area2 L J.y a c (0,E) = d L a E := by
  obtain ⟨b,hb,hq,hm⟩ := J.branch B (J.cover E he)
  rw [Q_zero] at hq hm
  have hs := allowed_greatest B.hL B.ha.continuousOn (J.range he).1.le
  have hh : b ≤ lastAllowed L a E := hs.2 ⟨J.yz_sub (Ioo_subset_Icc_self hb),hq.le⟩
  have hr := (J.bounds (J.cover _ he)).2.2
  rw [Q_zero] at hr
  have hl : b = lastAllowed L a E := by
    refine le_antisymm hh (le_of_not_gt fun h => ?_)
    rcases le_total (lastAllowed L a E) J.z with ht|ht
    · obtain ⟨d,hd,hd',_⟩ := hm _ ⟨hb.1.le.trans hh,ht⟩
      exact (sub_nonpos.mpr hs.1.2).not_gt (hd'.symm ▸ mul_pos (J.kp.trans hd) (sub_pos.mpr h))
    exact (sub_nonpos.mpr hs.1.2).not_gt (J.kp.trans (hr _ ⟨ht,hs.1.1.2⟩))
  have hi := ((cont_V B.ha.continuousOn).sub (continuousOn_const (c := E))).sqrt
  have hj := (hi.mono (Icc_subset_Icc J.hy.le (hb.2.le.trans J.hz.le))).intervalIntegrable_of_Icc
    (μ := volume) hb.1.le
  have hk := (hi.mono (Icc_subset_Icc_left (J.hy.le.trans hb.1.le))).intervalIntegrable_of_Icc
    (μ := volume) (hb.2.le.trans J.hz.le)
  have hz : (∫ x in J.y..b, Real.sqrt (V a x-E)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    rw [uIoc_of_le hb.1.le]
    filter_upwards with t ht
    obtain ⟨d,hd,hd',_⟩ := hm t ⟨ht.1.le,ht.2.trans hb.2.le⟩
    rw [hd']
    exact Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (J.kp.trans hd).le
      (sub_nonpos.mpr ht.2))
  simp only [Pi.sub_apply] at hj hk
  change barrier L J.y (Q L a c 0) E = _
  rw [Q_zero,barrier,← intervalIntegral.integral_add_adjacent_intervals hj hk,hz,zero_add,d,hl]

end Patch

end BoundaryControl.Proof.Endpoint
