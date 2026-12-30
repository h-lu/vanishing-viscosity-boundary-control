module

public import Solution.CompactControl

/-! A fixed energy neighborhood of a contact with a uniform increasing branch and a separated final barrier. -/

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


structure Zone (L y z k : ℝ) (a c : ℝ → ℝ) (p : ℝ × ℝ) : Prop where
  range : p.2 ∈ Ioo (m L a) (V a L)
  left : k < p.2-Q L a c p.1 y
  slope : ∀ x ∈ Icc y z, k < D L (Q L a c p.1) x
  right : ∀ x ∈ Icc z L, k < Q L a c p.1 x-p.2

structure Patch (L : ℝ) (a c : ℝ → ℝ) where
  y : ℝ
  z : ℝ
  k : ℝ
  hy : 0 < y
  hz : z < L
  yz : y < z
  kp : 0 < k
  U : Set (ℝ × ℝ)
  ho : IsOpen U
  zone : ∀ p ∈ U, Zone L y z k a c p
  l : ℝ
  r : ℝ
  gap : 0 < r-l
  cover : ∀ e ∈ Icc l r, ((0:ℝ),e) ∈ U

theorem Q_zero (L : ℝ) (a c : ℝ → ℝ) : Q L a c 0 = V a := by
  ext
  simp [Q]

variable (B : Band L a c 0)
include B


theorem zone_near (hy : 0 ≤ y) (hz : z ≤ L) (h : y < z) (he : E ∈ Ioo (m L a) (V a L))
    (hl : V a y < E) (hs : ∀ x ∈ Icc y z, 0 < D L (V a) x)
    (hr : ∀ x ∈ Icc z L, E < V a x) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ p in 𝓝 ((0:ℝ),E), Zone L y z k a c p := by
  have hi := Icc_subset_Icc hy hz
  have hj := Icc_subset_Icc_left (hy.trans h.le) (b := L)
  obtain ⟨s,hsp,h₁⟩ := compact_min h.le
    ((d_smooth B.hL (V_smooth B.ha)).continuousOn.mono hi) hs
  obtain ⟨t,htp,h₂⟩ := compact_min hz
    (((cont_V B.ha.continuousOn).mono hj).sub (continuousOn_const (c := E)))
    (fun _ hx => sub_pos.mpr (hr _ hx))
  let k := min ((E-V a y)/2) (min s t)
  have hk : 0 < k := lt_min (half_pos (sub_pos.mpr hl)) (lt_min hsp htp)
  have h₃ : ∀ᶠ p in 𝓝 ((0:ℝ),E), k < p.2-Q L a c p.1 y := by
    have hc : Continuous (fun p : ℝ × ℝ => p.2-Q L a c p.1 y) := by unfold Q; fun_prop
    exact hc.continuousAt.tendsto.eventually_const_lt (by
      dsimp; rw [Q_zero]
      exact (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hl)))
  have h₄ : ∀ᶠ p in 𝓝 ((0:ℝ),E), ∀ x ∈ Icc y z, k < D L (Q L a c p.1) x := by
    apply compact_eventually isCompact_Icc
    intro x hx
    have hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => D L (Q L a c p.1.1) p.2)
        (univ ×ˢ Icc y z) :=
      (jet_joint B (U := (univ : Set (ℝ × ℝ)) ×ˢ Icc y z) 1 contDiffOn_fst.fst contDiffOn_snd (fun _ ht => hi ht.2)).continuousOn
    have hd := hc ((0,E),x) ⟨mem_univ _,hx⟩
    rw [ContinuousWithinAt,nhdsWithin_prod_eq,nhdsWithin_univ] at hd
    exact hd.eventually_const_lt (by
      dsimp; rw [Q_zero]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (h₁ x hx))
  have h₅ : ∀ᶠ p in 𝓝 ((0:ℝ),E), ∀ x ∈ Icc z L, k < Q L a c p.1 x-p.2 := by
    apply compact_eventually isCompact_Icc
    intro x hx
    have hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Q L a c p.1.1 p.2 - p.1.2)
        (univ ×ˢ Icc z L) :=
      ((q_joint B (U := (univ : Set (ℝ × ℝ)) ×ˢ Icc z L) contDiffOn_fst.fst contDiffOn_snd (fun _ ht => hj ht.2)).sub
        contDiffOn_fst.snd).continuousOn
    have hd := hc ((0,E),x) ⟨mem_univ _,hx⟩
    rw [ContinuousWithinAt,nhdsWithin_prod_eq,nhdsWithin_univ] at hd
    exact hd.eventually_const_lt (by
      dsimp; rw [Q_zero]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (h₂ x hx))
  refine ⟨k,hk,?_⟩
  filter_upwards [h₃,h₄,h₅,continuous_snd.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds he.1 he.2)] with p hp hs hr he using ⟨he,hp,hs,hr⟩


theorem patch_exists (he : E ∈ Z L a) (hv : E < V a L) :
    ∃ J : Patch L a c, E ∈ Ioo J.l J.r := by
  have hm : 0 < m L a := by simpa using B.low
  obtain ⟨he',ht,hd⟩ := simple_contact B.hL B.ha hm he hv
  have hc := (d_smooth B.hL (V_smooth B.ha)).continuousOn.continuousAt
    (Icc_mem_nhds ht.1 ht.2)
  have h := (hc.tendsto.eventually_const_lt hd).and
    (show ∀ᶠ t in 𝓝 (lastAllowed L a E), t ∈ Ioo 0 L from Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨y,z,hb,H⟩ := compact_around h
  have hyz := hb.1.trans hb.2
  have hy := (H _ (left_mem_Icc.mpr hyz.le)).2
  have hz := (H _ (right_mem_Icc.mpr hyz.le)).2
  have hl : V a y < E := by
    obtain ⟨x,hx,hs⟩ := mvt (V_smooth B.ha) (Ioo_subset_Icc_self hy)
      (Ioo_subset_Icc_self ht)
    rw [uIcc_of_le hb.1.le] at hx
    rw [edge_eq B.hL B.ha.continuousOn he.1] at hs
    exact sub_pos.mp (hs.symm ▸ mul_pos (H _ (Icc_subset_Icc_right hb.2.le hx)).1
      (sub_pos.mpr hb.1))
  obtain ⟨k,hk,hk'⟩ := zone_near B hy.1.le hz.2.le hyz ⟨he',hv⟩ hl
    (fun t h => (H _ h).1)
    (fun t h => past B.hL B.ha.continuousOn he.1.1 rfl ⟨hb.2.trans_le h.1,h.2⟩)
  obtain ⟨p,q,l,r,hp,hlr,hzone⟩ := compact_rectangle hk'
  obtain ⟨l',hl₁,hl₂⟩ := exists_between hlr.1
  obtain ⟨r',hr₁,hr₂⟩ := exists_between hlr.2
  exact ⟨⟨y,z,k,hy.1,hz.2,hyz,hk,Ioo p q ×ˢ Ioo l r,isOpen_Ioo.prod isOpen_Ioo,
    fun p h => hzone _ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩,l',r',
    sub_pos.mpr (hl₂.trans hr₁),fun _ h => ⟨hp,Icc_subset_Ioo hl₁ hr₂ h⟩⟩,hl₂,hr₁⟩

end BoundaryControl.Proof.Endpoint
