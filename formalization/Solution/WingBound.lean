module

public import Solution.Closing

/-! Estimating finite modal sums from the two rays. The bound is independent of the size and spacing of the family. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Contour

open Complex
open HalfLine Spectrum

variable {d E R T t h : ℝ} {u p z : ℂ} {f g : ℂ → ℂ}


variable {γ C : ℝ}

theorem arc_estimate (hh : 0 < h) (hγ : 0 < γ) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hu : ‖u‖ ≤ 2) (hb : ∀ t ≥ 0, h * ‖f (path d u t)‖ ≤ C * Real.exp (-γ*t/h)) :
    ‖arc d u 0 R f‖ ≤ 2*C/γ := by
  let a := -(γ/h)
  have ha : a < 0 := neg_neg_of_pos (div_pos hγ hh)
  have hm (t : ℝ) (ht : t ∈ Ioc 0 R) :
      ‖u * f (path d u t)‖ ≤ 2*C/h * Real.exp (a*t) := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
    rw [show a*t = -γ*t/h by unfold a; ring,div_mul_eq_mul_div,le_div_iff₀ hh]
    linarith only [hb t ht.1.le]
  apply (intervalIntegral.norm_integral_le_of_norm_le hr (Eventually.of_forall hm)
    ((show Continuous (fun t => 2*C/h * Real.exp (a*t)) by fun_prop).intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp ha.ne,
    integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  have ne : 0 ≤ 2*C/h := by positivity
  calc
    _ ≤ 2*C/h * (a⁻¹*(0-1)) := by
      apply mul_le_mul_of_nonneg_left _ ne
      exact mul_le_mul_of_nonpos_left (sub_le_sub_right (Real.exp_pos _).le _) (inv_nonpos.mpr ha.le)
    _ = _ := by unfold a; field_simp; ring

def costFactor (γ : ℝ) := 2/(Real.pi*γ)

theorem costFactor_pos (hγ : 0 < γ) : 0 < costFactor γ := by unfold costFactor; positivity

theorem wing_estimate {ι : Type} {S : Finset ι} {w b : ι → ℝ} (hf : Decays f)
    (hd : 0 < d) (hw : ∀ i ∈ S, d < w i) (hh : 0 < h) (hγ : 0 < γ) (hc : 0 ≤ C)
    (hb : ∀ {t z}, Ray d t z → h * ‖f z * cauchy S w b z‖ ≤ C * Real.exp (-γ*t/h)) :
    ‖∑ i ∈ S, (b i:ℂ) * f (w i)‖ ≤ costFactor γ * C := by
  have ht : ‖residue * ∑ i ∈ S, (b i:ℂ) * f (w i)‖ ≤ 2*C/γ + 2*C/γ := by
    apply le_of_tendsto (wing_sum hf hd hw b).norm
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
    apply (norm_sub_le _ _).trans
    exact add_le_add
      (arc_estimate hh hγ hr hc (by simpa [one_add_one_eq_two] using (norm_add_le (1:ℂ) I))
        (fun _ hy => hb (upper hd hy)))
      (arc_estimate hh hγ hr hc (by simpa [one_add_one_eq_two] using (norm_sub_le (1:ℂ) I))
        (fun _ hy => hb (lower hd hy)))
  rw [norm_mul,residue,norm_mul,norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_ofNat] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*Real.pi)
  apply ht.trans_eq
  unfold costFactor
  field_simp
  ring

end BoundaryControl.Proof.Contour
