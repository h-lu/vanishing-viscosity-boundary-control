module

public import Solution.Laplace

/-! Evaluation of the reflected packet, including the norm of the finite inverse multiplier. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine

variable {ι : Type} {S : Finset ι} {w : ι → ℝ} {i j : ι} {z : ℂ} {h : ℝ}


def cauchy (S : Finset ι) (w b : ι → ℝ) (z : ℂ) :=
  ∑ i ∈ S, (b i:ℂ) / ((w i:ℂ)-z)

theorem plus_ne {v : ℝ} (hv : 0 < v) (hz : 0 < z.re) : (v:ℂ)+z ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at h
  linarith

theorem blaschke_ne (hw : ∀ i, 0 < w i) (hz : 0 < z.re)
    (hne : ∀ i ∈ S, (w i:ℂ) ≠ z) : blaschke S w z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi =>
    div_ne_zero (sub_ne_zero.mpr (hne i hi)) (plus_ne (hw i) hz)

theorem inverse_norm (hw : ∀ i, 0 < w i) (hz : 0 < z.re)
    (hne : ∀ i ∈ S, (w i:ℂ) ≠ z) : ‖(blaschke S w z)⁻¹‖ =
    Real.exp (∑ i ∈ S, Spectrum.gain (w i) z) := by
  rw [norm_inv,blaschke, norm_prod,← Finset.prod_inv_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Spectrum.gain,Real.exp_sub,
    Real.exp_log (norm_pos_iff.mpr (plus_ne (hw i) hz)),
    Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hne i hi))),ratio,norm_div,inv_div]

variable [DecidableEq ι]

theorem lap_reversed (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hh : 0 < h)
    (hi : i ∈ S) (hz : 0 < z.re) :
    lap (reversed S w h i) (z/h) =
      ↑h * (blaschke (S.erase i) w z / ((w i:ℂ)+z)) := by
  have hp : 0 < (z/h).re := by rw [Complex.div_ofReal_re]; exact div_pos hz hh
  rw [reversed,packet,lap_sum hp,fraction hw hwi hi (fun j _ => plus_ne (hw j) hz),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lap_scaled hh hz (hw j)]
  ring

theorem lap_reflect (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hh : 0 < h)
    (hz : 0 < z.re) (hne : ∀ i ∈ S, (w i:ℂ) ≠ z) (b : ι → ℝ) :
    ↑h * cauchy S w b z = (blaschke S w z)⁻¹ * lap (reflectPacket S w h b) (z/h) := by
  have hp : 0 < (z/h).re := by rw [Complex.div_ofReal_re]; exact div_pos hz hh
  apply mul_left_cancel₀ (blaschke_ne hw hz hne)
  rw [mul_inv_cancel_left₀ (blaschke_ne hw hz hne),reflectPacket,lap_sum hp,cauchy,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hB : blaschke S w z = ratio (w i) z * blaschke (S.erase i) w z :=
    (S.mul_prod_erase _ hi).symm
  rw [lap_reversed hw hwi hh hi hz,hB,ratio]
  have h₁ := plus_ne (hw i) hz
  have h₂ := sub_ne_zero.mpr (hne i hi)
  field_simp

omit [DecidableEq ι] in
theorem cauchy_bound (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hh : 0 < h)
    (hz : 0 < z.re) (hne : ∀ i ∈ S, (w i:ℂ) ≠ z) (b : ι → ℝ) :
    h * ‖cauchy S w b z‖ ≤ Real.exp (∑ i ∈ S, Spectrum.gain (w i) z) *
      (‖packet S w h b‖ / Real.sqrt (2*(z.re/h))) := by
  classical
  have hp : 0 < (z/h).re := by rw [Complex.div_ofReal_re]; exact div_pos hz hh
  have he := congrArg norm (lap_reflect hw hwi hh hz hne b)
  have ht := lap_bound (reflectPacket S w h b) hp
  rw [reflect_norm S hw hwi hh,Complex.div_ofReal_re] at ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,norm_mul,
    inverse_norm hw hz hne] at he
  exact he.trans_le (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)

end BoundaryControl.Proof.HalfLine
