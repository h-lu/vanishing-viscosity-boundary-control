module

public import Solution.Actions

/-! Comparison of the attained time with twice the transport transit time, as in §5.3. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L : ℝ} {a : ℝ → ℝ}

private theorem pointwise_bound {p m : ℝ} (hp : 0 < p) (hm : 0 < m) (hb : m ≤ p^2) :
    (Real.sqrt 2 * m) * p⁻¹ ≤ p + Real.sqrt (p^2 + m) - 2 * Real.sqrt (p^2 - m) := by
  let q := Real.sqrt (p^2 + m)
  let r := Real.sqrt (p^2 - m)
  let s := Real.sqrt 2
  have hq : q^2 = p^2 + m := Real.sq_sqrt (by positivity)
  have hr : r^2 = p^2 - m := Real.sq_sqrt (sub_nonneg.mpr hb)
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by norm_num)
  have hqp : p ≤ q := (Real.le_sqrt hp.le (by positivity)).mpr (le_add_of_nonneg_right hm.le)
  have hu : q ≤ s*p := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg (zero_le_one.trans hs1) hp.le, by rw [mul_pow, hs]; linarith⟩
  have hv : (s-1) * (q+p) ≤ p := by
    calc
      _ ≤ (s-1) * (s*p+p) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hu _) (sub_nonneg.mpr hs1)
      _ = (s^2 - 1)*p := by ring
      _ = p := by rw [hs]; ring
  have hplus : (s-1)*m ≤ (q-p)*p := by
    calc
      _ = (q-p)*((s-1)*(q+p)) := by rw [show m = q^2 - p^2 by linarith]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hqp)
  have hminus : m ≤ (2*p-2*r)*p := by nlinarith [sq_nonneg (p-r)]
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  change s*m ≤ (p + q - 2*r)*p
  linarith

theorem d_le_full (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    {E : ℝ} (hE : m L a ≤ E) :
    d L a E ≤ ∫ x, Real.sqrt (V a x - E) ∂dx L := by
  have hb := (allowed_greatest hL ha hE).1.1
  rw [integral_dx hL.le]
  exact intervalIntegral.integral_mono_interval hb.1 hb.2 le_rfl
    (Eventually.of_forall fun x => Real.sqrt_nonneg _)
    (ContinuousOn.intervalIntegrable_of_Icc hL.le ((cont_V ha).sub continuousOn_const).sqrt)

theorem action_lower (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) :
    (Real.sqrt 2 * m L a) * (∫ x, (p a x)⁻¹ ∂dx L) ≤ G L a (m L a) := by
  have hs := (drift_sign hL ha).mp hm
  have hp := integrable_dx (cont_p ha)
  have hi : Integrable (fun x => (p a x)⁻¹) (dx L) :=
    integrable_dx ((cont_p ha).inv₀ fun _ hx => (p_pos hs hx).ne')
  have hq : Integrable (fun x => Real.sqrt (V a x + m L a)) (dx L) :=
    integrable_dx ((cont_V ha).add continuousOn_const).sqrt
  have hr : Integrable (fun x => Real.sqrt (V a x - m L a)) (dx L) :=
    integrable_dx ((cont_V ha).sub continuousOn_const).sqrt
  have hsum : Integrable (fun x => p a x + Real.sqrt (V a x + m L a)) (dx L) := hp.add hq
  unfold G A P
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (d_le_full hL ha (le_refl (m L a))) (by norm_num : (0 : ℝ) ≤ 2)) _)
  rw [← integral_const_mul, ← integral_add hp hq, ← integral_const_mul,
    ← integral_sub hsum (hr.const_mul 2)]
  refine integral_mono_ae (hi.const_mul (Real.sqrt 2 * m L a)) (hsum.sub (hr.const_mul 2)) ?_
  filter_upwards [ae_Icc L] with x hx
  exact pointwise_bound (p_pos hs hx) hm (m_le ha hx)

/-- Ordinary real value of the full transit integral in the nonzero case. -/
def tauReal (L : ℝ) (a : ℝ → ℝ) := ∫ x, (p a x)⁻¹ ∂dx L

theorem tauReal_eq (L : ℝ) (a : ℝ → ℝ) :
    tauReal L a = 2 * transit L a := by
  rw [tauReal, transit, ← integral_const_mul]
  simp_rw [p, inv_div, div_eq_mul_inv]

theorem tauReal_pos (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hs : Positive L a ∨ Negative L a) : 0 < tauReal L a := by
  rw [tauReal_eq L a]
  exact mul_pos (by norm_num) (transit_pos hL ha hs)

theorem sqrt_two_mul_tauReal_le_star (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hm : 0 < m L a) : Real.sqrt 2 * tauReal L a ≤ starTime L a := by
  apply le_of_mul_le_mul_right _ hm
  rw [mul_right_comm]
  exact (action_lower hL ha hm).trans (G_le_star hL ha hm
    (left_mem_Icc.mpr (m_le ha (right_mem_Icc.mpr hL.le))))

theorem tauReal_lt_star (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hm : 0 < m L a) : tauReal L a < starTime L a := by
  have ht := tauReal_pos hL ha ((drift_sign hL ha).mp hm)
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact (lt_mul_of_one_lt_left ht hs).trans_le (sqrt_two_mul_tauReal_le_star hL ha hm)

theorem sqrt_two_mul_tau_le_star (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hn : Negative L a) :
    ENNReal.ofReal (Real.sqrt 2) * tau L a ≤ ENNReal.ofReal (starTime L a) := by
  rw [tau_of_sign ha (.inr hn), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (sqrt_two_mul_tauReal_le_star hL ha ((drift_sign hL ha).mpr (.inr hn)))

end BoundaryControl.Proof
