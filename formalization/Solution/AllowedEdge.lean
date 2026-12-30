module

public import Solution.PointFlux

/-! The rightmost allowed point, including the case of a stationary or boundary turning point. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


variable {b δ t : ℝ}

theorem full_allowed (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (he : V a L ≤ E) :
    lastAllowed L a E = L := by
  have hx := right_mem_Icc.mpr hL.le
  have hs := allowed_greatest hL ha ((m_le ha hx).trans he)
  exact le_antisymm hs.1.1.2 (hs.2 ⟨hx,he⟩)

theorem edge_eq (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (he : E ∈ Icc (m L a) (V a L)) :
    V a (lastAllowed L a E) = E := by
  have hs := allowed_greatest hL ha he.1
  have hx := hs.1.1
  have hc := (cont_V ha).mono (Icc_subset_Icc_left hx.1)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hx.2 hc (show E ∈ Icc _ _ from ⟨hs.1.2,he.2⟩)
  have h := hs.2 (show t ∈ {x ∈ Icc 0 L | V a x ≤ E} from
    ⟨⟨hx.1.trans ht.1,ht.2⟩,ht'.le⟩)
  rwa [le_antisymm ht.1 h]

theorem after_edge (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (he : E ∈ Icc (m L a) (V a L)) (hx : x ∈ Icc (lastAllowed L a E) L) :
    E ≤ V a x := by
  rcases hx.1.eq_or_lt with h|h
  · exact ((congrArg (V a) h.symm).trans (edge_eq hL ha he)).ge
  have hs := allowed_greatest hL ha he.1
  by_contra! hn
  exact h.not_ge (hs.2 ⟨⟨hs.1.1.1.trans h.le,hx.2⟩,hn.le⟩)

theorem reverse_tail (t : ℝ) (ht : t ∈ Icc 0 (L-b)) :
    L-t ∈ Icc b L := by constructor <;> linarith [ht.1,ht.2]

def barrierSpeed (L : ℝ) (a : ℝ → ℝ) (E δ t : ℝ) :=
  Real.sqrt (V a (L-t) - E - δ)

theorem barrier_cont (ha : ContinuousOn a (Icc 0 L)) (hb : 0 ≤ b) :
    ContinuousOn (barrierSpeed L a E δ) (Icc 0 (L-b)) :=
  ((((rev_cont (cont_V ha)).sub continuousOn_const).sub
    continuousOn_const).sqrt).mono (Icc_subset_Icc_right (sub_le_self L hb))

theorem barrier_action (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (he : m L a ≤ E+2*δ) (hd : 0 < δ) :
    d L a (E+2*δ) ≤ ∫ t in (0:ℝ)..L-lastAllowed L a (E+2*δ), barrierSpeed L a E δ t := by
  have hx := (allowed_greatest hL ha he).1.1
  change _ ≤ ∫ t in _.._, (fun s => Real.sqrt (V a s - E - δ)) (L-t)
  rw [intervalIntegral.integral_comp_sub_left (f := fun s => Real.sqrt (V a s-E-δ)) L,sub_sub_cancel,sub_zero]
  have hc := (cont_V ha).mono (Icc_subset_Icc_left hx.1)
  apply intervalIntegral.integral_mono_on hx.2
    ((hc.sub continuousOn_const).sqrt.intervalIntegrable_of_Icc hx.2)
    (((hc.sub continuousOn_const).sub continuousOn_const).sqrt.intervalIntegrable_of_Icc hx.2)
  intro t _
  apply Real.sqrt_le_sqrt
  simp only [Pi.sub_apply]
  linarith

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


include G in
theorem energy_shift (i : Level L a c h) (hd : h*G.B.N ≤ δ) :
    m L a ≤ i.energy + δ := by
  refine sub_le_iff_le_add.mp (i.energy_lower G.H ?_)
  intro x hx
  have hh := mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (G.B.W_bound _ hx)) G.hh.le
  unfold Q
  linarith [m_le G.B.ha.continuousOn hx]

end Gapped

end BoundaryControl.Proof.Spectrum
