module

public import Solution.TurningProfile

/-! The normalized decaying solution of the linear turning equation spans a single ray. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


theorem area_large : Tendsto linearArea atTop atTop := by
  have hc : Continuous (fun t : ℝ => Real.sqrt (-t)) := by fun_prop
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (t+1)] with R hR h
  have ha := neg_le_neg hR
  have h₁ := intervalIntegral.integral_mono_on (f := fun _ : ℝ => (1:ℝ)) (μ := volume)
    ha intervalIntegrable_const (hc.intervalIntegrable _ _) (by
      intro x hx
      exact Real.one_le_sqrt.mpr (by linarith [hx.2]))
  have h₂ := intervalIntegral.integral_mono_interval (le_refl (-R)) ha
    (by norm_num : (-1:ℝ) ≤ 0) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (hc.intervalIntegrable (μ := volume) (-R) 0)
  apply le_trans _ (h₁.trans h₂)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  linarith

theorem const_zero (hd : ∀ t, HasDerivAt u 0 t) (x y : ℝ) : u x = u y :=
  is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x y

namespace Profile

variable (P Q : Profile M)


def gain (R : ℝ) := grow R (P.u (-R)) (P.v (-R))

theorem scaled_gain : Tendsto (fun R => P.gain R * Real.exp (linearArea R)) atTop (𝓝 1) := by
  apply Ratio.squeeze (a := fun _ => 1) _ (tail_small M) tendsto_const_nhds
  filter_upwards [tail_zone M] with R hr
  have h := (P.incoming R hr.1 hr.2).mul (Real.exp_pos (linearArea R)).le
  rwa [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h

theorem decays : Tendsto P.gain atTop (𝓝 0) := by
  have h := P.scaled_gain.mul (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp area_large))
  simpa only [Function.comp_def,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    mul_one,mul_zero,show (fun R => P.gain R) = P.gain from rfl] using! h

def wr (t : ℝ) := P.u t*Q.v t - P.v t*Q.u t

theorem wr_const (x y : ℝ) : P.wr Q x = P.wr Q y := by
  apply const_zero
  intro t
  convert ((P.du t).mul (Q.dv t)).sub ((P.dv t).mul (Q.du t)) using 1 <;> try rfl
  ring

theorem wr_bound (hr : 0 < R) : |P.wr Q 0| ≤ P.gain R * Q.gain R := by
  rw [P.wr_const Q 0 (-R),wr]
  have h := neg_nonpos.mpr hr.le
  have h₁ := P.up _ h
  have h₂ := P.vp _ h
  have h₃ := Q.up _ h
  have h₄ := Q.vp _ h
  have hp := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hr)
  unfold gain grow position velocity
  rw [add_mul,mul_add,mul_add,
    show Real.sqrt (Real.sqrt R)*P.u (-R)*(Q.v (-R)/Real.sqrt (Real.sqrt R)) =
      P.u (-R)*Q.v (-R) by field_simp,
    show P.v (-R)/Real.sqrt (Real.sqrt R)*(Real.sqrt (Real.sqrt R)*Q.u (-R)) =
      P.v (-R)*Q.u (-R) by field_simp]
  rw [abs_le]
  have ha : 0 ≤ Real.sqrt (Real.sqrt R)*P.u (-R)*(Real.sqrt (Real.sqrt R)*Q.u (-R)) :=
    by positivity
  have hb : 0 ≤ P.v (-R)/Real.sqrt (Real.sqrt R)*(Q.v (-R)/Real.sqrt (Real.sqrt R)) :=
    by positivity
  constructor <;> linarith [mul_nonneg h₁ h₄,mul_nonneg h₂ h₃]

theorem wr_zero : P.wr Q 0 = 0 := by
  have h := P.decays.mul Q.decays
  rw [zero_mul] at h
  apply abs_nonpos_iff.mp
  exact ge_of_tendsto h ((eventually_gt_atTop 0).mono fun _ hr => P.wr_bound Q hr)

end Profile

end BoundaryControl.Proof.Turning
