module

public import Solution.Gauge

/-! Elapsed-time reversal in the weak formulation. The exact same control works for every finite list of modes. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T h E : ℝ} {a c φ : ℝ → ℝ}
variable {y₀ : Data L} {f : Data T} {y : Lp ℝ 2 ((dx T).prod (dx L))}

/-- Backward cylinder test obtained from one mode. -/
def modeTest (a : ℝ → ℝ) (h T E : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-E * (T - z.1) / h) * modeState a h φ z.2

theorem modeTest_smooth (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hm : Mode L a c h E φ) (T : ℝ) :
    ContDiffOn ℝ 2 (modeTest a h T E φ) (Icc 0 T ×ˢ Icc 0 L) := by
  have hs := state_smooth hL ha hm
  exact ((contDiffOn_const.mul (contDiffOn_const.sub contDiff_fst.contDiffOn)).div_const h).exp.mul
    (hs.comp contDiff_snd.contDiffOn fun _ hz => hz.2)

theorem modeTest_equation (hL : 0 < L) (hh : 0 < h) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hm : Mode L a c h E φ) {t x : ℝ} (hx : x ∈ Ioo 0 L) :
    testOperator a c h (modeTest a h T E φ) t x = 0 := by
  let R := Real.exp (-E * (T-t) / h)
  have hd := (((((hasDerivAt_id' t).const_sub T).const_mul (-E)).div_const h).exp).mul_const
    (modeState a h φ x)
  have hs := state_equation hL hh ha hm hx
  unfold testOperator modeTest
  dsimp only
  rw [hd.deriv, deriv_const_mul_field', deriv_const_mul_field,
    show (fun r => a r * (R * modeState a h φ r)) =
      (fun r => R * (a r * modeState a h φ r)) from funext fun _ => mul_left_comm _ _ _,
    deriv_const_mul_field]
  change R * (-E * -1 / h) * modeState a h φ x + h * (R * _) + R * _ - c x * (R * _) = 0
  calc
    _ = R * (h * deriv (deriv (modeState a h φ)) x +
      deriv (fun r => a r * modeState a h φ r) x - c x * modeState a h φ x -
      (-E / h) * modeState a h φ x) := by ring
    _ = 0 := by rw [hs, sub_self, mul_zero]

theorem weak_single_mode (hL : 0 < L) (hh : 0 < h) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hw : WeakNullTrajectory L a c h T y₀ f y) (hm : Mode L a c h E φ) :
    (∫ x, y₀ x * (Real.exp (-E*T/h) * modeState a h φ x) ∂dx L) +
    (∫ t, f (T-t) * (h * (Real.exp (-E*t/h) * derivWithin φ (Icc 0 L) 0)) ∂dx T) = 0 := by
  have hb (t : ℝ) (_ : t ∈ Icc 0 T) :
      modeTest a h T E φ (t, 0) = 0 ∧ modeTest a h T E φ (t, L) = 0 := by
    simp [modeTest, modeState, hm.2.1, hm.2.2.1]
  have hw' := hw _ (modeTest_smooth hL ha hm T) hb
  have hz : (∫ z, y z * testOperator a c h (modeTest a h T E φ) z.1 z.2
      ∂(dx T).prod (dx L)) = 0 := by
    rw [← integral_zero (G := ℝ) (μ := (dx T).prod (dx L))]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_Ioo L)] with z hx
    rw [modeTest_equation hL hh ha hm hx, mul_zero]
  rw [hz, zero_add] at hw'
  refine Eq.trans ?_ hw'
  congr 1
  · simp only [modeTest, sub_zero]
  · rw [← reverse_integral T (fun t => h * f t *
      derivWithin (fun r => modeTest a h T E φ (t,r)) (Icc 0 L) 0)]
    apply integral_congr_ae
    filter_upwards with t
    simp only [modeTest, sub_sub_cancel, derivWithin_const_mul_field, state_left hL ha hm]
    ring

/-- The weak trajectory forces (2.3) for arbitrary finite combinations.
No density, spectral sign, simplicity or nonzero-flux assumption is used. -/
theorem weak_implies_terminal (hL : 0 < L) (hh : 0 < h) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hw : WeakNullTrajectory L a c h T y₀ f y) : TerminalZero L a c h T y₀ f := by
  intro n E φ hm
  let U (j : Fin n) (x : ℝ) := y₀ x *
    (Real.exp (-E j*T/h) * modeState a h (φ j) x)
  let W (j : Fin n) (t : ℝ) := f (T-t) *
    (h * (Real.exp (-E j*t/h) * derivWithin (φ j) (Icc 0 L) 0))
  have hu (j : Fin n) (_ : j ∈ Finset.univ) : Integrable (U j) (dx L) := by
    exact (Lp.memLp y₀).integrable_mul
      (memLp_dx (continuousOn_const.mul (state_smooth hL ha (hm j)).continuousOn))
  have hw' (j : Fin n) (_ : j ∈ Finset.univ) : Integrable (W j) (dx T) := by
    have hf : MemLp (fun t => f (T-t)) 2 (dx T) :=
      (Lp.memLp f).comp_measurePreserving (reversal T)
    have hc : Continuous fun t => h * (Real.exp (-E j*t/h) * derivWithin (φ j) (Icc 0 L) 0) :=
      continuous_const.mul ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const h)).mul continuous_const)
    exact hf.integrable_mul (memLp_dx hc.continuousOn)
  have h₁ (x : ℝ) : y₀ x * adjoint a h E φ T x = ∑ j, U j x := by
    simp only [adjoint, Finset.mul_sum, U, modeState, gauge]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₂ (t : ℝ) : f (T-t) * flux L h E φ t = ∑ j, W j t := by
    simp only [flux, Finset.mul_sum, W]
  simp_rw [h₁, h₂]
  rw [integral_finsetSum _ hu, integral_finsetSum _ hw', ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => weak_single_mode hL hh ha hw (hm j)

end BoundaryControl.Proof
