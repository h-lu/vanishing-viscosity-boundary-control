module

public import Solution.Spike

/-! The local variational lower bound for the diagonal of the resolvent. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

variable {k M : ℝ} {χ : ℝ → ℝ}

theorem spike_form (H : Medium L a c h) (hk : 0 < k) (hx : x ∈ Icc 0 L)
    (hχ : ContDiff ℝ 2 χ) (h₁ : ∀ y, |χ y| ≤ 1)
    (hD : ∀ y ∈ Icc 0 L, |deriv χ y| ≤ M)
    (hQ : ∀ y ∈ Icc 0 L, χ y ≠ 0 → Q L a c h y ≤ k^2) :
    form L a c h (spike k h x χ) (spike k h x χ) ≤
      ((k+h*M)^2 + k^2) * (h/k) := by
  have hh := H.hh
  have hs : Smooth L (spike k h x χ) :=
    (hχ.mul (seed_contDiff hh k x)).contDiffOn
  apply le_trans _ (mul_le_mul_of_nonneg_left (envelope_integral hk hh hx)
    (by positivity : 0 ≤ (k+h*M)^2+k^2))
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_dx (form_cont H hs hs))
    (((integrable_dx ((envelope_cont k h x).continuousOn.pow 2))).const_mul _)
  filter_upwards [ae_Ioo L] with y hy
  have hy' := Ioo_subset_Icc_self hy
  have hg := spike_grad hh hk ((hχ.differentiable (by decide)) y) (h₁ y) (hD y hy') x
  have hd := pow_le_pow_left₀ (mul_nonneg hh.le (abs_nonneg _)) hg 2
  rw [mul_pow,sq_abs,mul_pow] at hd
  rw [D_eq _ hy,← sq,← sq,add_mul]
  apply add_le_add hd
  by_cases hz : χ y = 0
  · rw [spike,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : |spike k h x χ y| ≤ envelope k h x y := by
    rw [spike,abs_mul,abs_of_pos (show 0 < seed k h x y from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (h₁ y)).trans (seed_le hh hk x y)
  exact mul_le_mul (hQ y hy' hz) (sq_le_sq.mpr (he.trans (le_abs_self _))) (sq_nonneg _)
    (sq_nonneg _)

theorem local_cutoff (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hx : x ∈ Ioo 0 L) (hk : p a x < k) :
    ∃ χ : ContDiffBump x, χ 0 = 0 ∧ χ L = 0 ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ Icc 0 L, χ y ≠ 0 → Q L a c h y ≤ k^2 := by
  obtain ⟨t,ht,ht'⟩ := exists_between (show V a x < k^2 from
    pow_lt_pow_left₀ hk (p_nonneg _ _) (by decide))
  have hV := (cont_V ha.continuousOn).continuousAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) (hV (gt_mem_nhds ht)))
  let χ : ContDiffBump x := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have hs (y : ℝ) (hy : χ y ≠ 0) : y ∈ Ioo 0 L ∧ V a y < t :=
    hball (Metric.mem_ball.mpr (lt_of_not_ge (fun he => hy (χ.zero_of_le_dist he))))
  refine ⟨χ, by_contradiction fun hn => (lt_irrefl _ (hs 0 hn).1.1),
    by_contradiction fun hn => (lt_irrefl _ (hs L hn).1.2),?_⟩
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (W_cont hL ha hc.continuousOn)
  have hh : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h*N < k^2 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
      (gt_mem_nhds (by simpa using ht'))
  filter_upwards [hh,self_mem_nhdsWithin] with h hh (hp : 0 < h) y hy hn
  have hb := hN y hy
  rw [Real.norm_eq_abs] at hb
  exact (add_le_add (hs y hn).2.le
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hp.le)).trans hh.le

theorem diag_local (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a) (hx : x ∈ Ioo 0 L)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < (2 * p a x)⁻¹) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ S : Finset (Level L a c h), r < diag S x := by
  have hp := p_pos ((drift_sign hL ha.continuousOn).mp hm) (Ioo_subset_Icc_self hx)
  have he : 2 * p a x * r < 1 := by
    rw [← one_div] at hr'
    exact (lt_div_iff₀' (by positivity : 0 < 2*p a x)).mp hr'
  have hh : ∀ᶠ k : ℝ in 𝓝[>] (p a x), 2*k*r < 1 :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousWithinAt
      (gt_mem_nhds he)
  obtain ⟨k,hk,hkr⟩ := ((show ∀ᶠ k in 𝓝[>] (p a x), p a x < k from
    self_mem_nhdsWithin).and hh).exists
  have hk' := hp.trans hk
  obtain ⟨χ,h₀,h₁,hQ⟩ := local_cutoff hL ha hc hx hk
  have hχ : ContDiff ℝ 2 χ := χ.contDiff (n := 2)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ.continuous_deriv (by decide)).continuousOn (s := Icc 0 L)
  have hc' : ∀ᶠ h in 𝓝[>] (0:ℝ),
      r*((k+h*M)^2 + k^2) < k * Real.exp (-k*h)^2 := by
    have h : Continuous fun h : ℝ =>
        k * Real.exp (-k*h)^2 - r*((k+h*M)^2 + k^2) := by fun_prop
    have hd : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < k * Real.exp (-k*s)^2 - r*((k+s*M)^2 + k^2) := by
      refine (h.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.eventually_const_lt ?_
      simp
      nlinarith [mul_lt_mul_of_pos_right hkr hk']
    exact hd.mono fun _ hs => sub_pos.mp hs
  filter_upwards [energy_gap hL ha hc (half_lt_self hm),hc',hQ,self_mem_nhdsWithin]
    with h hg hsmall hq (hh : 0 < h)
  have H : Medium L a c h := ⟨hL,ha,hc,hh⟩
  have hφ : Smooth L (spike k h x χ) := (hχ.mul (seed_contDiff hh k x)).contDiffOn
  refine diag_gt H (fun i => ?_) (Ioo_subset_Icc_self hx) hφ
    (by simp [spike,h₀]) (by simp [spike,h₁]) ?_
  · exact (half_pos hm).trans_le (hg i)
  have hb := spike_form H hk' (Ioo_subset_Icc_self hx) hχ
    (fun y => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one)
    (fun y hy => (Real.norm_eq_abs _).symm.trans_le (hM y hy)) hq
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hr)
  rw [spike,χ.eventuallyEq_one.eq_of_nhds,Pi.one_apply,one_mul,seed_center hh]
  field_simp
  simpa only [neg_mul] using hsmall

end BoundaryControl.Proof.Spectrum
