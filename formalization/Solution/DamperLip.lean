module

public import Solution.DamperTaylor

/-! On fixed interior intervals the contact exponential varies on scales no smaller than the square root of viscosity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Average

open Spectrum Turning Short Wave
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {J : Patch L a c} {f g : ℝ → ℝ}


theorem slope_size (hx : 0 ≤ x) (hK : 0 ≤ K) (hh : 0 < h)
    (hz : |z| * Real.sqrt h ≤ x+K*h) :
    |Real.exp (-x/h)*(-z/h)| ≤ (1+K)/Real.sqrt h := by
  have hp := Real.sqrt_pos_of_pos hh
  have hs : 1 ≤ Real.exp (x/h) := Real.one_le_exp_iff.mpr (div_nonneg hx hh.le)
  have h₁ : x/h + K ≤ (1+K)*Real.exp (x/h) := by
    linarith [Real.add_one_le_exp (x/h),mul_le_mul_of_nonneg_left hs hK]
  rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_div,abs_neg,abs_of_pos hh,neg_div,
    Real.exp_neg,inv_mul_eq_div,div_right_comm,div_le_div_iff₀ hh hp]
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right h₁ hh.le,mul_div_cancel₀ x hh.ne']

theorem damper_lip (hf : ContDiffOn ℝ 2 f (Icc l r)) (hp : ∀ x ∈ Icc l r, 0 ≤ f x)
    (hs : l < s) (ht : t < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc s t, ∀ y ∈ Icc s t,
      |damper f h y-damper f h x| ≤ K/Real.sqrt h * |y-x| := by
  obtain ⟨u,hu₁,hu₂⟩ := exists_between hs
  obtain ⟨v,hv₁,hv₂⟩ := exists_between ht
  obtain ⟨M,hM,hm⟩ := taylor_local hf hu₁ hv₂
  have ha : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  refine ⟨1+M,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha.eventually_le_const (sub_pos.mpr hu₂),
    ha.eventually_le_const (sub_pos.mpr hv₁)] with h (hh : 0 < h) hl hr
  have hj := Icc_subset_Icc hu₁.le hv₂.le
  have hi := Icc_subset_Icc hu₂.le hv₁.le
  refine fun x hx y hy => variation
    (((hf.continuousOn.mono (hi.trans hj)).neg.div_const _).rexp) ?_ hx hy
  intro z hz
  have hz' := hi (Ioo_subset_Icc_self hz)
  have hd := ((hf.differentiableOn (by decide)).differentiableAt
    (Icc_mem_nhds (hu₁.trans_le hz'.1) (hz'.2.trans_lt hv₂))).hasDerivAt
  refine ⟨_,(hd.neg.div_const h).exp,slope_size (hp _ (hj hz')) hM hh ?_⟩
  have h₁ (w : ℝ) (hw : w ∈ Icc u v) : -(deriv f z*(w-z)) ≤ f z+M*(w-z)^2 := by
    linarith [(abs_le.mp (hm z hz' w hw)).2,hp _ (hj hw)]
  have hp' := Real.sqrt_pos_of_pos hh
  have h₂ := h₁ (z+Real.sqrt h) (by constructor <;> linarith [hz.1,hz.2])
  have h₃ := h₁ (z-Real.sqrt h) (by constructor <;> linarith [hz.1,hz.2])
  rw [add_sub_cancel_left,Real.sq_sqrt hh.le] at h₂
  rw [sub_right_comm,sub_self,zero_sub,neg_sq,Real.sq_sqrt hh.le] at h₃
  rw [← abs_of_nonneg hp'.le,← abs_mul,abs_le]
  constructor <;> linarith

end BoundaryControl.Proof.Endpoint.Average
