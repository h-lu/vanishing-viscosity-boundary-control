module

public import Solution.LocalODELimit

/-! Convergence of the rescaled potential and of its forbidden action on compact intervals. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


def linearArea (R : ℝ) := ∫ t in -R..0, Real.sqrt (-t)

theorem linearArea_nonneg (hr : 0 ≤ R) : 0 ≤ linearArea R :=
  intervalIntegral.integral_nonneg (neg_nonpos.mpr hr) (fun _ _ => Real.sqrt_nonneg _)

theorem layers_span (M : ℝ) :
    Tendsto (fun a : Layer M => a.l+a.r) (layers M) atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [layers_long M t] with a ha using ha.1.trans (le_add_of_nonneg_right a.rp.le)

theorem layer_points (M t : ℝ) : ∀ᶠ a in layers M, t ∈ Icc (-a.l) a.r := by
  filter_upwards [layers_long M |t|] with a ha
  exact ⟨neg_le.mpr ((neg_le_abs _).trans ha.1),(le_abs_self _).trans ha.2⟩

namespace Layer

variable (a : Layer M)

theorem local_q (ht : t ∈ Icc (-a.l) a.r) : |a.q t| ≤ M*|t| := by
  have h := variation a.qc (fun x hx => ⟨_,a.dq x hx,a.high _ (Ioo_subset_Icc_self hx)⟩)
    (show (0:ℝ) ∈ Icc (-a.l) a.r from ⟨neg_nonpos.mpr a.lp.le,a.rp.le⟩) ht
  simpa only [a.center,sub_zero] using h

theorem local_w (ht : t ∈ Icc (-a.l) a.r) : |a.w t+1| ≤ M/(a.l+a.r)*|t| := by
  have h := variation (M := M/(a.l+a.r)) a.wc (fun x hx => by
      obtain ⟨f,hf,hb⟩ := a.dw x hx
      exact ⟨_,hf,(le_div_iff₀ (add_pos a.lp a.rp)).mpr hb⟩)
    (show (0:ℝ) ∈ Icc (-a.l) a.r from ⟨neg_nonpos.mpr a.lp.le,a.rp.le⟩) ht
  simpa only [a.slope,sub_neg_eq_add,sub_zero] using h

theorem linear (hr : 0 ≤ R) (hl : R ≤ a.l) (hs : R ≤ a.r) (ht : t ∈ Icc (-R) R) :
    |a.q t+t| ≤ M/(a.l+a.r)*R*R := by
  have hi := Icc_subset_Icc (neg_le_neg hl) hs
  have hp := div_nonneg a.mp.le (add_pos a.lp a.rp).le
  have h := variation (M := M/(a.l+a.r)*R) ((a.qc.mono hi).add continuousOn_id) (fun x hx =>
    ⟨_,(a.dq x (Ioo_subset_Ioo (neg_le_neg hl) hs hx)).add (hasDerivAt_id' x),
      (a.local_w (hi (Ioo_subset_Icc_self hx))).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr (Ioo_subset_Icc_self hx)) hp)⟩)
    (show (0:ℝ) ∈ Icc (-R) R from ⟨neg_nonpos.mpr hr,hr⟩) ht
  simp only [Pi.add_apply,a.center,add_zero,sub_zero,id] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg hp hr))

end Layer

theorem q_limit (M t : ℝ) : Tendsto (fun a : Layer M => a.q t) (layers M) (𝓝 (-t)) := by
  have hh := ((((tendsto_const_nhds (x := M)).div_atTop (layers_span M)).mul_const |t|).mul_const |t|)
  simp only [zero_mul] at hh
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [layers_long M |t|,hh.eventually_lt_const he] with a ha hb
  rw [Real.dist_eq,sub_neg_eq_add]
  exact (a.linear (abs_nonneg _) ha.1 ha.2 (abs_le.mp le_rfl)).trans_lt hb

theorem sqrt_distance (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x-y| := by
  have h (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p ≤ q) :
      |Real.sqrt p - Real.sqrt q| ≤ Real.sqrt |p-q| := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (abs_nonneg _),abs_of_nonpos (sub_nonpos.mpr he)]
    linarith only [Real.sq_sqrt hp,Real.sq_sqrt hq,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg p)]
  rcases le_total x y with he|he
  · exact h _ _ hx hy he
  rw [abs_sub_comm,abs_sub_comm x]
  exact h _ _ hy hx he


theorem area_limit (M : ℝ) (hr : 0 ≤ R) :
    Tendsto (fun a : Layer M => a.area R) (layers M) (𝓝 (linearArea R)) := by
  have hh := (((((tendsto_const_nhds (x := M)).div_atTop (layers_span M)).mul_const R).mul_const
    R).sqrt.mul_const R)
  simp only [zero_mul,Real.sqrt_zero] at hh
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [layers_long M R,hh.eventually_lt_const he] with a ha hb
  have hj := Icc_subset_Icc (neg_le_neg ha.1) a.rp.le
  have hc : Continuous (fun t : ℝ => Real.sqrt (-t)) := by fun_prop
  rw [Real.dist_eq,Layer.area,linearArea,← intervalIntegral.integral_sub
    ((a.qc.sqrt.mono hj).intervalIntegrable_of_Icc (neg_nonpos.mpr hr))
    (hc.intervalIntegrable _ _),← Real.norm_eq_abs]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.sqrt (M/(a.l+a.r)*R*R)) ?_) ?_
  · intro t ht
    rw [uIoc_of_le (neg_nonpos.mpr hr)] at ht
    have h₁ := Ioc_subset_Icc_self ht
    have hp : 0 ≤ a.q t := by
      rcases h₁.2.eq_or_lt with he|he
      · rw [he,a.center]
      exact (a.left (hj h₁) he).le
    rw [Real.norm_eq_abs]
    exact (sqrt_distance hp (neg_nonneg.mpr h₁.2)).trans (Real.sqrt_le_sqrt (by
      rw [sub_neg_eq_add]
      exact a.linear hr ha.1 ha.2 (Icc_subset_Icc_right hr h₁)))
  · rwa [zero_sub,neg_neg,abs_of_nonneg hr]

end BoundaryControl.Proof.Turning
