module

public import Solution.CriticalFrame

/-! Exact norm identities before and after restriction to the actual observation interval, including all dilation factors. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}

variable {f : ℂ → ℂ} {modes : Modes L a c h}


theorem shifted_sq (q : ℝ → ℝ) (T : ℝ) (hr : 0 < r) :
    r * (∫ X, q (T+r*X)^2 ∂HalfLine.measure) = ∫ t in Ioi T, q t^2 := by
  have he := integral_comp_mul_left_Ioi (fun t => q (T+t)^2) 0 hr
  rw [mul_zero,smul_eq_mul] at he
  rw [HalfLine.measure,he,mul_inv_cancel_left₀ hr.ne',← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self
      ((Ioi T).indicator (fun t => q t^2)) T]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp [indicator])

theorem cell_sq (q : ℝ → ℝ) (L : ℝ) (hr : 0 < r) :
    r * (∫ X, ((Ioc 0 L).indicator (fun t => q t^2)) (r*X) ∂HalfLine.measure) =
      ∫ t, q t^2 ∂dx L := by
  rw [HalfLine.measure,integral_comp_mul_left_Ioi _ _ hr,mul_zero,smul_eq_mul,
    mul_inv_cancel_left₀ hr.ne',integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self,
    integral_Ioc_eq_integral_Ioo,dx]

theorem readout_zero (X : ℝ) (hg : ∀ z, F X z = 0) (g : HalfLine.Space) :
    readout F g X = 0 := by simp [readout,leg,beam,hg]

namespace Scaling
variable (D : Scaling L a c)


namespace Frame
variable {D : Scaling L a c} (H : D.Frame S)
include H

theorem space_cut (hg : Groups modes S b) (hX : 0 < X) :
    ‖readout (D.spaceKernel ⟨h,S⟩) (D.input S b) X‖^2 =
    a 0^2 * ((Ioc 0 L).indicator (fun t => modes.state (tauReal L a) t^2))
      ((a 0*D.width h)*X) := by
  have hx : 0 < D.site (a 0*X) h := mul_pos (mul_pos H.h₀ hX) (D.wp H.hh)
  rw [show (a 0*D.width h)*X = D.site (a 0*X) h by unfold site; ring]
  by_cases he : D.site (a 0*X) h ≤ L
  · rw [H.space_at hg hX.le ⟨hx.le,he⟩,indicator_of_mem (show _ ∈ Ioc 0 L from ⟨hx,he⟩),
      norm_mul,mul_pow,Complex.norm_of_nonneg H.h₀.le,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hf : ∀ z, D.spaceKernel ⟨h,S⟩ X z = 0 := fun z => by
    simp [spaceKernel,boundary,he]
  rw [indicator_of_notMem (show D.site (a 0*X) h ∉ Ioc 0 L from fun h => he h.2),
    readout_zero X hf]; simp

theorem state_energy (hg : Groups modes S b) :
    D.width h * power (D.spaceKernel ⟨h,S⟩) (D.input S b) =
      a 0 * (∫ x, modes.state (tauReal L a) x^2 ∂dx L) := by
  have he := cell_sq (modes.state (tauReal L a)) L (mul_pos H.h₀ (D.wp H.hh))
  rw [power,integral_congr_ae (pos_ae.mono fun _ h => H.space_cut hg h),
    integral_const_mul,← he]
  ring

theorem tail_energy (hg : Groups modes S b) :
    D.width h * power (D.timeKernel ⟨h,S⟩) (D.input S b) =
      ∫ t in Ioi (tauReal L a), modes.out t^2 := by
  rw [power,← shifted_sq modes.out _ (D.wp H.hh)]
  congr 1
  apply integral_congr_ae
  filter_upwards [pos_ae] with X hX
  rw [H.time_value hg hX.le,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem full_energy (hg : Groups modes S b) :
    D.width h * ‖D.input S b‖^2 = ∫ t in Ioi (0:ℝ), modes.out t^2 := by
  rw [input,reflect_norm S H.gap.some.positive (energy_injective _ _ _ _) (D.vp H.hh),
    norm_square _ (packet_ae S H.gap.some.positive (D.vp H.hh) _),
    ← shifted_sq modes.out _ (D.wp H.hh),hg.signal_eq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [zero_add,signal,signal]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := D.vp H.hh
  rw [show -i.energy*(D.width h*t)/h = -i.energy*t/D.vertex h by
    rw [div_eq_div_iff H.hh.ne' hv.ne']
    linear_combination -i.energy*t*D.wh H.hh]

theorem split_energy (hg : Groups modes S b) :
    (∫ t, modes.out t^2 ∂dx (tauReal L a)) =
      D.width h * (‖D.input S b‖^2 - power (D.timeKernel ⟨h,S⟩) (D.input S b)) := by
  have hu := packet_ae S H.gap.some.positive H.hh b
  rw [← hg.signal_eq] at hu
  rw [mul_sub,H.full_energy hg,H.tail_energy hg,← show ‖packet S Level.energy h b‖^2 =
    ∫ t in Ioi (0:ℝ), modes.out t^2 by exact norm_square _ hu,half_split hu H.ht.le]
  ring

end Frame

end Scaling

end BoundaryControl.Proof.Critical
