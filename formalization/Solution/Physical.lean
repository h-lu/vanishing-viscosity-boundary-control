module

public import Solution.Recovery

/-! The transform appearing in the inversion formula is bounded by the real observed norm on exactly the physical interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}


def observed (S : Finset ι) (w b : ι → ℝ) (h T : ℝ) :=
  Real.sqrt (∫ t, signal S w h b t ^ 2 ∂dx T)

theorem abs_average {q : ℝ → ℝ} (ht : 0 ≤ T) (hq : Continuous q) :
    (∫ t, |q t| ∂dx T) ≤ Real.sqrt T * Real.sqrt (∫ t, q t^2 ∂dx T) := by
  have hu := memLp_dx (L := T) (f := fun _ => 1) continuousOn_const
  have hv := memLp_dx (L := T) hq.abs.continuousOn
  let u := hu.toLp _
  let v := hv.toLp _
  have he : inner ℝ u v = ∫ t, |q t| ∂dx T := by
    rw [pairing u v hv.coeFn_toLp]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with t he
    rw [show u t = 1 from he,one_mul]
  have hn : Real.sqrt T = ‖u‖ := by
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg u),norm_square u hu.coeFn_toLp]
    simp [int_const_dx ht]
  have hv' : Real.sqrt (∫ t, q t^2 ∂dx T) = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v),norm_square v hv.coeFn_toLp]
    simp
  rw [hn,hv',← he]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

def oscillation (h : ℝ) (z : ℂ) (t : ℝ) := Complex.exp (z*t/h)

theorem readout_integral (he : 0 < E) (hh : 0 < h) (hz : z.re = 0) (T : ℝ) :
    (∫ t in (0:ℝ)..T, ↑(Real.exp (-E*t/h)) * oscillation h z t) =
      ↑h*readout (T/h) E z := by
  have hn : (E:ℂ)-z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hv
    exact he.ne (hz.symm.trans (congrArg re hv.symm))
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  let K := fun t : ℝ => -(h:ℂ)/((E:ℂ)-z) * Complex.exp ((z-↑E)*↑t/↑h)
  have hd (t : ℝ) : HasDerivAt K (↑(Real.exp (-E*t/h))*oscillation h z t) t := by
    convert ((((hasDerivAt_id' t).ofReal_comp.const_mul (z-↑E)).div_const (↑h:ℂ)).cexp.const_mul
      (-(h:ℂ)/((E:ℂ)-z))) using 1
    rw [oscillation,Complex.ofReal_exp,← Complex.exp_add,
      show (↑(-E*t/h):ℂ) + z*↑t/↑h = (z-↑E)*↑t/↑h by push_cast; ring]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := K) (fun t _ => hd t)
    (Continuous.intervalIntegrable (by unfold oscillation; fun_prop) _ _)]
  unfold K readout damp
  rw [Complex.ofReal_exp,← Complex.exp_add,show -z * (↑(-(T/h)):ℂ) + ↑(-E*(T/h)) =
    (z-↑E)*↑T/↑h by push_cast; ring]
  simp only [ofReal_zero,mul_zero,zero_div,Complex.exp_zero]
  ring

theorem readings_integral (hw : ∀ i ∈ S, 0 < w i) (hh : 0 < h) (hz : z.re = 0)
    (b : ι → ℝ) (T : ℝ) :
    (∫ t in (0:ℝ)..T, ↑(signal S w h b t) * oscillation h z t) =
      ↑h * readings S w b (T/h) z := by
  simp only [signal,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,readings,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul,readout_integral (hw i hi) hh hz]
    ring
  exact fun i _ => Continuous.intervalIntegrable (by unfold oscillation; fun_prop) _ _

theorem readings_le (hw : ∀ i ∈ S, 0 < w i) (hh : 0 < h) (hz : z.re = 0)
    (b : ι → ℝ) (ht : 0 ≤ T) :
    ‖readings S w b (T/h) z‖ ≤ Real.sqrt T * observed S w b h T / h := by
  have hc : Continuous (signal S w h b) := by unfold signal; fun_prop
  have he : ‖(h:ℂ)‖ = h := by simp [abs_of_pos hh]
  rw [le_div_iff₀' hh,← show ‖(h:ℂ) * readings S w b (T/h) z‖ =
    h * ‖readings S w b (T/h) z‖ by rw [norm_mul,he],
    ← readings_integral hw hh hz]
  apply le_trans _ (abs_average ht hc)
  rw [integral_dx ht]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun t _ => ?_)
    (hc.abs.intervalIntegrable _ _)
  simp [oscillation,Complex.norm_exp,Complex.div_ofReal_re,hz,Real.norm_eq_abs]

end BoundaryControl.Proof.Short
