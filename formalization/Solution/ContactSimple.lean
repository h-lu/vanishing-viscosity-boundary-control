module

public import Solution.ClosedTaylor

/-! Every contact below the terminal potential is interior with a simple rightmost turning point. -/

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


theorem no_inverse (hb : b < L) :
    ¬IntegrableOn (fun x : ℝ => (x-b)⁻¹) (Ioo b L) volume := by
  intro h
  have hi := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr h).comp_add_right b
  simp only [add_sub_cancel_right,sub_self] at hi
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hb.le)).mp hi
  have hn := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ))
    (sub_pos.mpr hb)).mp (by simpa only [Real.rpow_neg_one] using hi')
  exact lt_irrefl _ hn

theorem contact_slope (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hm : 0 < m L a)
    (he : E ∈ Z L a) (hv : E < V a L) (hb : b = lastAllowed L a E) :
    0 < D L (V a) b := by
  have hc := ha.continuousOn
  have hj := (allowed_greatest hL hc he.1.1).1.1
  have h₁ := edge_eq hL hc he.1
  rw [← hb] at hj h₁
  have hb' : b < L := lt_of_le_of_ne hj.2 fun h => hv.ne (h₁.symm.trans (congrArg (V a) h))
  obtain ⟨M,hM,h⟩ := d_bound hL (V_smooth ha)
  obtain ⟨hi,_⟩ := contact_integral hL hc hm he hv hb
  by_contra! hn
  apply no_inverse hb'
  apply (hi.const_mul (Real.sqrt M)).mono'
    ((measurable_id.sub measurable_const).inv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := b) (b := L))]
    with x hx
  have hx' : x ∈ Icc 0 L := ⟨hj.1.trans hx.1.le,hx.2.le⟩
  have ht := taylor hL (V_smooth ha) (Subset.refl _) h hj hx'
  have hp := sub_pos.mpr hx.1
  have hv' := sub_pos.mpr (past hL hc he.1.1 hb (Ioo_subset_Ioc_self hx))
  have hl : Real.sqrt (V a x - E) ≤ Real.sqrt M * (x-b) := by
    rw [← Real.sqrt_sq hp.le,← Real.sqrt_mul hM.le]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp ht).2,mul_nonpos_of_nonpos_of_nonneg hn hp.le])
  change ‖(x-b)⁻¹‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show 1/Real.sqrt (V a x-E) ≤ travel a E x from le_add_of_nonneg_left (by positivity))
      (Real.sqrt_nonneg M))
  have hs := Real.sqrt_pos_of_pos hv'
  rw [mul_one_div,← one_div,div_le_div_iff₀ hp hs,one_mul]
  exact hl

theorem simple_contact (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hm : 0 < m L a)
    (he : E ∈ Z L a) (hv : E < V a L) :
    m L a < E ∧ lastAllowed L a E ∈ Ioo 0 L ∧
      0 < D L (V a) (lastAllowed L a E) := by
  have hs := contact_slope hL ha hm he hv rfl
  have hc := ha.continuousOn
  have hj := (allowed_greatest hL hc he.1.1).1.1
  have h₁ := edge_eq hL hc he.1
  have ht : lastAllowed L a E ∈ Ioo 0 L :=
    ⟨contact_left hL hc hm he hv,lt_of_le_of_ne hj.2 fun h =>
      hv.ne (h₁.symm.trans (congrArg (V a) h))⟩
  refine ⟨lt_of_le_of_ne he.1.1 ?_,ht,hs⟩
  intro h
  have hl : IsLocalMin (V a) (lastAllowed L a E) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with t ht
    exact (h₁.trans h.symm).trans_le (m_le hc ht)
  exact hs.ne' ((d_at (V_smooth ha) ht).deriv.symm.trans hl.deriv_eq_zero)

end BoundaryControl.Proof.Endpoint
