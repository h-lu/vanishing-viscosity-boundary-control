module

public import Solution.CutWave

/-! Normalization of the cut wave by a first-order integral identity for its exponential envelope. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}


def fall (y w x : ℝ) := Real.exp (-(x-y)/w)

theorem fall_cont (y w : ℝ) : Continuous (fall y w) := by unfold fall; fun_prop

theorem fall_deriv (x y w : ℝ) : HasDerivAt (fall y w) (fall y w x * (-1/w)) x :=
  ((((hasDerivAt_id' x).sub_const y).neg).div_const w).exp

theorem fall_integral (x y : ℝ) (hw : 0 < k) :
    (∫ t in y..x, fall y k t) ≤ k := by
  have hd (t : ℝ) : HasDerivAt (fun t => -k*fall y k t) (fall y k t) t := by
    convert (fall_deriv t y k).const_mul (-k) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((fall_cont _ _).intervalIntegrable _ _),show fall y k y = 1 by simp [fall]]
  linarith [mul_pos hw (show 0 < fall y k x from Real.exp_pos _)]

theorem taper_bound (hy : y < L) (hx : x ∈ Icc y L) :
    0 ≤ taper L y x ∧ taper L y x ≤ 1 := by
  have hp := sub_pos.mpr hy
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (sub_le_sub_right hx.2 y)),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr hx.1) hp.le)⟩

theorem taper_cont (L y : ℝ) : Continuous (taper L y) := by unfold taper; fun_prop

theorem wave_energy (hy : y < L) (hw : 0 < k) :
    |(∫ t in y..L, taper L y t^2*fall y k t)-k| ≤ 2*k/(L-y)*k := by
  have hp := sub_pos.mpr hy
  have ht (x : ℝ) : HasDerivAt (taper L y) (-(1/(L-y))) x :=
    (((hasDerivAt_id' x).sub_const y).div_const (L-y)).const_sub 1
  have hd (x : ℝ) : HasDerivAt (fun t => -k*(taper L y t^2*fall y k t))
      (taper L y x^2*fall y k x + 2*k/(L-y)*(taper L y x*fall y k x)) x := by
    convert (((ht x).pow 2).mul (fall_deriv x y k)).const_mul (-k) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    field_simp
    ring
  have hc := (taper_cont L y).mul (fall_cont y k)
  have hc' := ((taper_cont L y).pow 2).mul (fall_cont y k)
  have h₁ : IntervalIntegrable (fun t => taper L y t^2*fall y k t) volume y L :=
    hc'.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => taper L y t*fall y k t) volume y L :=
    hc.intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (h₁.add (h₂.const_mul (2*k/(L-y))))
  rw [intervalIntegral.integral_add h₁ (h₂.const_mul _),intervalIntegral.integral_const_mul,
    show taper L y L = 0 by simp [taper,hp.ne'],show taper L y y = 1 by simp [taper],
    show fall y k y = 1 by simp [fall]] at he
  have hl : 0 ≤ (∫ t in y..L, taper L y t*fall y k t) :=
    intervalIntegral.integral_nonneg hy.le (fun t ht => mul_nonneg
      (taper_bound hy ht).1 (Real.exp_pos _).le)
  have hu := (intervalIntegral.integral_mono_on hy.le h₂ ((fall_cont y k).intervalIntegrable y L)
    fun t ht => mul_le_of_le_one_left (Real.exp_pos _).le (taper_bound hy ht).2).trans
      (fall_integral _ _ hw)
  rw [abs_le]
  have hm : 0 < 2*k/(L-y) := by positivity
  constructor <;> linarith only [he,mul_le_mul_of_nonneg_left hu hm.le,
    mul_nonneg hm.le hl,mul_pos hm hw]

end BoundaryControl.Proof.Endpoint.Wave
