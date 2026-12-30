module

public import Solution.ForwardGrowth

/-! A real transfer estimate from a zero endpoint, with a variable comparison speed. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x r t E M K : ℝ} {a c q u v k : ℝ → ℝ}


theorem Flow.energy {b : ℝ → ℝ} (s : Flow L h q u v)
    (hL : 0 < L) (hh : 0 < h) (hk : ContinuousOn k (Icc 0 L))
    (hp : ∀ x ∈ Ioo 0 L, 0 < k x) (hb : ContinuousOn b (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, ∃ r, HasDerivAt k r x ∧
      |r| / k x + (|k x + q x| / Real.sqrt (k x))/h ≤ b x)
    (hx : x ∈ Icc 0 L) :
    k x * u x ^2 + v x ^2 ≤ (k 0 * u 0 ^2 + v 0 ^2) * Real.exp (Dirichlet.prim b x) := by
  have he := s.system.energy hL hh hk hp hb (fun t ht => by
    obtain ⟨r,hr,hle⟩ := hd t ht
    exact ⟨r,hr,by rwa [sub_zero,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]⟩) hx
  simpa only [spatialEnergy,Complex.norm_real,Real.norm_eq_abs,sq_abs] using he

theorem Flow.transfer {p : ℝ → ℝ} {β : ℝ} (s : Flow L h q u v)
    (hL : 0 < L) (hh : 0 < h) (hu : u 0 = 0) (hK : 0 < K) (hβ : 0 ≤ β)
    (hk : ContinuousOn k (Icc 0 L)) (hp : ∀ x ∈ Icc 0 L, K^2 ≤ k x)
    (hc : ContinuousOn p (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, ∃ r, HasDerivAt k r x ∧
      |r| / k x + (|k x + q x| / Real.sqrt (k x))/h ≤ β + 2*p x/h)
    (hx : x ∈ Icc 0 L) :
    |u x| ≤ Real.exp (β*L/2)/K * Real.exp ((∫ t in (0:ℝ)..x, p t)/h) * |v 0| := by
  have he := s.energy hL hh hk (fun _ ht =>
    (pow_pos hK 2).trans_le (hp _ (Ioo_subset_Icc_self ht)))
    (b := fun t => β+2*p t/h)
    (continuousOn_const.add ((continuousOn_const.mul hc).div_const h)) hd hx
  have hi : IntervalIntegrable p volume 0 x :=
    (hc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  rw [hu,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,Dirichlet.prim,
    intervalIntegral.integral_add intervalIntegrable_const ((hi.const_mul 2).div_const h),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul] at he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hK,← Real.exp_add]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_comm _ (K^2)]
  apply (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hp _ hx) (sq_nonneg _))
    (sq_nonneg (v x))).trans
  apply he.trans
  rw [mul_pow,sq_abs,mul_comm _ (v 0 ^ 2),sq (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hx.2 hβ]

theorem speed_bound {r k α w p N : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hN : 0 ≤ N) (hk : α ≤ k) (hr : |r| ≤ N)
    (hw : |w| ≤ 2*p*Real.sqrt k + h*N) :
    |r|/k + (|w|/Real.sqrt k)/h ≤ N/α + N/Real.sqrt α + 2*p/h := by
  have hp := Real.sqrt_pos_of_pos (hα.trans_le hk)
  have h₁ := div_le_div₀ hN hr hα hk
  have h₂ := div_le_div_of_nonneg_right hw hp.le
  rw [add_div,mul_div_cancel_right₀ _ hp.ne',mul_div_assoc] at h₂
  have h₃ := h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div₀ hN le_rfl (Real.sqrt_pos_of_pos hα) (Real.sqrt_le_sqrt hk)) hh.le))
  apply (add_le_add h₁ (div_le_div_of_nonneg_right h₃ hh.le)).trans_eq
  rw [add_div,mul_div_cancel_left₀ _ hh.ne']
  ring

end BoundaryControl.Proof.Spectrum
