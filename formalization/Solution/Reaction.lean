module

public import Solution.Duality

/-! Constant shifts of the reaction term and their exact two-sided cost comparison. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T h κ C M : ℝ} {a c c' : ℝ → ℝ}

namespace Modes

variable (u : Modes L a c' h) (hc : ∀ x ∈ Ioo 0 L, c' x = c x + κ)

include hc in
def unshift : Modes L a c h where
  n := u.n
  E := fun j => u.E j - h*κ
  φ := u.φ
  mode := by
    intro j
    obtain ⟨hd,hl,hr,he⟩ := u.mode j
    refine ⟨hd,hl,hr,fun x hx => ?_⟩
    specialize he x hx
    rw [hc x hx] at he
    linarith

private theorem unshift_factor (hh : 0 < h) (e t : ℝ) :
    Real.exp (-(e-h*κ)*t/h) = Real.exp (κ*t) * Real.exp (-e*t/h) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

theorem state_unshift (hh : 0 < h) (t x : ℝ) :
    (u.unshift hc).state t x = Real.exp (κ*t) * u.state t x := by
  simp only [state, adjoint, unshift, unshift_factor hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem out_unshift (hh : 0 < h) (t : ℝ) :
    (u.unshift hc).out t = Real.exp (κ*t) * u.out t := by
  simp only [out, flux, unshift, unshift_factor hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Modes

theorem cost_shift_bound (hL : 0 < L) (hh : 0 < h) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ∀ x ∈ Ioo 0 L, c' x = c x + κ)
    (hM : 0 ≤ M) (ht : ∀ t ∈ Icc 0 T, Real.exp (κ*t) ≤ Real.exp (κ*T) * M)
    (hC : 0 ≤ C) (hb : cost L a c h T ≤ ENNReal.ofReal C) :
    cost L a c' h T ≤ ENNReal.ofReal (M*C) := by
  rw [cost_le_iff hL ha (mul_nonneg hM hC)]
  intro u
  let v := u.unshift hc
  have hf : (∫ t, v.out t ^ 2 ∂dx T) ≤
      (Real.exp (κ*T)*M)^2 * (∫ t, u.out t ^ 2 ∂dx T) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (v.out_energy T) ((u.out_energy T).const_mul _)
    filter_upwards [ae_Icc T] with t ht'
    rw [show v.out t = _ from u.out_unshift hc hh t, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (ht _ ht') 2) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Real.exp_pos (κ*T)))
  calc
    _ = (∫ x, v.state T x ^ 2 ∂dx L) := by
      simp_rw [v, Modes.state_unshift _ hc hh, mul_pow, integral_const_mul]
    _ ≤ C ^ 2 * (∫ t, v.out t ^ 2 ∂dx T) := (cost_le_iff hL ha hC).mp hb v
    _ ≤ _ := (mul_le_mul_of_nonneg_left hf (sq_nonneg C)).trans_eq (by ring)

/-- Equation (2.14). No strict sign condition is imposed on the original spectrum. -/
theorem cost_shift (hL : 0 < L) (hh : 0 < h) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hκ : 0 ≤ κ) (hc : ∀ x ∈ Ioo 0 L, c' x = c x + κ) :
    ENNReal.ofReal (Real.exp (-κ*T)) * cost L a c h T ≤ cost L a c' h T ∧
    cost L a c' h T ≤ cost L a c h T := by
  constructor
  · by_cases ht : cost L a c' h T = ⊤
    · rw [ht]; exact le_top
    have he := ENNReal.ofReal_toReal ht
    have hc' (x) (hx : x ∈ Ioo 0 L) : c x = c' x + -κ := by rw [hc x hx]; ring
    have hb (t) (ht' : t ∈ Icc 0 T) : Real.exp (-κ*t) ≤ Real.exp (-κ*T) * Real.exp (κ*T) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [ht'.1]
    have h₁ := cost_shift_bound hL hh ha hc' (Real.exp_pos _).le hb ENNReal.toReal_nonneg he.ge
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, he] at h₁
    refine (mul_le_mul_right h₁ _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_mul, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · by_cases ht : cost L a c h T = ⊤
    · rw [ht]; exact le_top
    have he := ENNReal.ofReal_toReal ht
    have hb (t) (ht' : t ∈ Icc 0 T) : Real.exp (κ*t) ≤ Real.exp (κ*T) * 1 := by
      rw [mul_one, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ht'.2 hκ
    simpa only [one_mul, he] using
      cost_shift_bound hL hh ha hc zero_le_one hb ENNReal.toReal_nonneg he.ge

end BoundaryControl.Proof
