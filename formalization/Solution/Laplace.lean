module

public import Solution.Mirror

/-! Complex evaluation of the Laplace transform on real half-line L², with its exact Cauchy–Schwarz constant. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine

variable {ι : Type} {S : Finset ι} {w : ι → ℝ} {i j : ι} {z : ℂ} {h : ℝ}


def lap (f : Space) (z : ℂ) : ℂ := ∫ t, (↑(f t):ℂ) * Complex.exp (-z * t) ∂measure

theorem lap_integrable (f : Space) (hz : 0 < z.re) :
    Integrable (fun t => (↑(f t):ℂ) * Complex.exp (-z * t)) measure := by
  have hm : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-z*t)) measure :=
    (show Continuous (fun t : ℝ => Complex.exp (-z*t)) by fun_prop).aestronglyMeasurable
  refine ((Lp.memLp f).norm.integrable_mul (exp_mem hz)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable).mul hm) ?_
  filter_upwards with t
  simp [Complex.norm_exp]

theorem lap_bound (f : Space) (hz : 0 < z.re) :
    ‖lap f z‖ ≤ ‖f‖ / Real.sqrt (2*z.re) := by
  let v := (Lp.memLp f).norm.toLp _
  have hv : ‖v‖ = ‖f‖ := by
    unfold v
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.memLp f).aestronglyMeasurable,Lp.norm_def]
  have hk : ‖kernel z.re‖ = (Real.sqrt (2*z.re))⁻¹ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [kernel_norm_sq hz,inv_pow,Real.sq_sqrt (by positivity),one_div]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ = inner ℝ v (kernel z.re) := by
      rw [pairing_ae (Lp.memLp f).norm.coeFn_toLp (kernel_ae hz)]
      apply integral_congr_ae
      filter_upwards with t
      simp [Complex.norm_exp]
    _ ≤ ‖v‖ * ‖kernel z.re‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ = _ := by rw [hv,hk,div_eq_mul_inv]

theorem lap_sum (hz : 0 < z.re) (S : Finset ι) (b : ι → ℝ) (f : ι → Space) :
    lap (∑ j ∈ S, b j • f j) z = ∑ j ∈ S, (b j:ℂ)*lap (f j) z := by
  let g := fun j => b j • f j
  have ht (j : ι) : Integrable (fun t : ℝ => (b j:ℂ) * (↑(f j t) * Complex.exp (-z*t))) measure :=
    (lap_integrable _ hz).const_mul _
  unfold lap
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => ht j)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_finsetSum S g,(eventually_all_finset S).mpr
    (fun j _ => Lp.coeFn_smul (b j) (f j))] with t h₁ h₂
  change (↑((∑ j ∈ S, g j : Space) t):ℂ) * _ = _
  rw [h₁,Finset.sum_apply,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold g
  rw [h₂ j hj,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

theorem lap_kernel {s : ℝ} (hs : 0 < s) (hz : 0 < z.re) :
    lap (kernel s) z = 1/((s:ℂ)+z) := by
  have ht : (-((s:ℂ)+z)).re < 0 := by simp; linarith
  calc
    _ = ∫ t in Ioi (0:ℝ), Complex.exp (-((s:ℂ)+z) * t) := by
      apply integral_congr_ae
      filter_upwards [kernel_ae hs] with t he
      rw [he,Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_neg]
      ring_nf
    _ = _ := by rw [integral_exp_mul_complex_Ioi ht,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,neg_div_neg_eq]

theorem lap_scaled (hh : 0 < h) (hz : 0 < z.re) {u : ℝ} (hu : 0 < u) :
    lap (kernel (u/h)) (z/h) = (h:ℂ)/((u:ℂ)+z) := by
  have hp : 0 < (z/h).re := by rw [Complex.div_ofReal_re]; exact div_pos hz hh
  rw [lap_kernel (div_pos hu hh) hp,Complex.ofReal_div,← add_div,one_div,inv_div]

end BoundaryControl.Proof.HalfLine
