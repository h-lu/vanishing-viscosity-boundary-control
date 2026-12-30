module

public import Solution.LocalLevel

/-! A mode near the last allowed point at any fixed energy, including the endpoints of the variational interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K t r s y : ℝ} {f g : ℝ → ℝ}


theorem trial_inside (hL : 0 < L) (hx : x ∈ Icc 0 L) (hr : 0 < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ f 0 = 0 ∧ f L = 0 ∧ 0 < pair L f f ∧
      ∀ t : ℝ, f t ≠ 0 → t ∈ Ioo 0 L ∧ |t-x| < r := by
  have hx' : x ∈ closure (Ioo 0 L) := by rwa [closure_Ioo hL.ne]
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx' r hr
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ioo_mem_nhds hy.1 hy.2) (Metric.isOpen_ball.mem_nhds
      (show y ∈ Metric.ball x r from Metric.mem_ball.mpr (by rwa [dist_comm]))))
  let χ : ContDiffBump y := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have hs (t : ℝ) (ht : χ t ≠ 0) : t ∈ Ioo 0 L ∧ |t-x| < r := by
    have ht' := hball (Metric.mem_ball.mpr (lt_of_not_ge (fun e => ht (χ.zero_of_le_dist e))))
    exact ⟨ht'.1,by rw [← Real.dist_eq]; exact Metric.mem_ball.mp ht'.2⟩
  refine ⟨χ,χ.contDiff (n := 2),by_contradiction fun hn => lt_irrefl _ (hs 0 hn).1.1,
    by_contradiction fun hn => lt_irrefl _ (hs L hn).1.2,?_,hs⟩
  rw [pair,integral_dx hL.le]
  refine intervalIntegral.integral_pos hL (χ.continuous.continuousOn.mul
    χ.continuous.continuousOn) (fun _ _ => mul_self_nonneg _)
    ⟨y,Ioo_subset_Icc_self hy,?_⟩
  rw [χ.eventuallyEq_one.eq_of_nhds,Pi.one_apply]
  norm_num

theorem edge_level (B : Band L a c 0) (he : E ∈ Icc (m L a) (V a L))
    (hd : 0 < δ) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ i : Level L a c h, |i.energy-E| < δ ∧
      ∃ x ∈ Ioo 0 L, |x-lastAllowed L a E| < r ∧ h < |i.φ x| ∧
        ∀ y ∈ Icc x L, E-δ/2 ≤ V a y := by
  have ha := B.ha.continuousOn
  let b := lastAllowed L a E
  have hb : b ∈ Icc 0 L := (allowed_greatest B.hL ha he.1).1.1
  obtain ⟨ρ,hρ,hv⟩ := Metric.continuousWithinAt_iff.mp (cont_V ha b hb) _ (half_pos hd)
  have hw (t : ℝ) (ht : t ∈ Icc 0 L) (ht' : |t-b| < ρ) : |V a t-E| < δ/2 := by
    have h := hv ht (Real.dist_eq _ _ ▸ ht')
    rwa [Real.dist_eq,show V a b = E from edge_eq B.hL ha he] at h
  obtain ⟨f,hf,hl,hl',hn,hs⟩ := trial_inside B.hL hb (lt_min hr hρ)
  have he' := B.m_pos.trans_le he.1
  filter_upwards [local_level B hd he' hf hl hl' hn
    (fun t ht ht' => hw t ht (lt_min_iff.mp (hs _ ht').2).2)] with h hlev
  obtain ⟨i,hi,x,hx,hf',hh⟩ := hlev
  have ht := hs x hf'
  refine ⟨i,hi,x,ht.1,(lt_min_iff.mp ht.2).1,hh,fun y hy => ?_⟩
  rcases le_total b y with h|h
  · exact (sub_le_self _ (half_pos hd).le).trans (after_edge B.hL ha he ⟨h,hy.2⟩)
  have h₁ : |y-b| < ρ := by
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [(abs_lt.mp (lt_min_iff.mp ht.2).2).1,hy.1]
  linarith [(abs_lt.mp (hw y ⟨hx.1.trans hy.1,hy.2⟩ h₁)).1]

end BoundaryControl.Proof.Spectrum
