module

public import Solution.LateBounds

/-! The true finite-interval observation differs from the half-line norm by an exponentially small tail when T exceeds twice the transit time. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

open Contour HalfLine

variable {L h T x t d γ : ℝ} {a c : ℝ → ℝ}
variable {u : Modes L a c h} {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}


theorem half_split {q : ℝ → ℝ} {v : HalfLine.Space} (hv : v =ᵐ[measure] q) (hT : 0 ≤ T) :
    ‖v‖^2 = (∫ t, q t^2 ∂dx T) + ∫ t in Ioi T, q t^2 := by
  have hi : IntegrableOn (fun t => q t^2) (Ioi (0:ℝ)) volume :=
    ((Lp.memLp v).ae_eq hv).integrable_sq
  rw [norm_square v hv,HalfLine.measure,← Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi hT)),integral_Ioc_eq_integral_Ioo]
  rfl

theorem tail_integral {q : ℝ → ℝ} {v : HalfLine.Space} (hv : v =ᵐ[measure] q) (hT : 0 ≤ T)
    {C : ℝ} (hb : ∀ t ≥ T, |q t| ≤ C * Real.exp (-(t-T))) :
    (∫ t in Ioi T, q t ^ 2) ≤ C^2 / 2 := by
  have hi : IntegrableOn (fun t => q t^2) (Ioi (0:ℝ)) volume :=
    ((Lp.memLp v).ae_eq hv).integrable_sq
  have he := integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) T
  calc
    _ ≤ ∫ t in Ioi T, (C^2 * Real.exp (2*T)) * Real.exp (-2*t) := by
      apply integral_mono_ae (hi.mono_set (Ioi_subset_Ioi hT))
        (Integrable.const_mul he _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply (sq_le_sq.mpr ((hb t (le_of_lt ht)).trans (le_abs_self _))).trans_eq
      rw [mul_pow,sq (Real.exp _),mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0),
        neg_mul,Real.exp_neg]
      field_simp

theorem lateFactor_zero (hd : 0 < d) (hγ : 0 < γ) :
    Tendsto (fun h => lateFactor h d γ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hw : Tendsto (fun h => -γ*d/h) (𝓝[>] (0:ℝ)) atBot := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hd)
  simpa only [mul_zero,Function.comp_apply,lateFactor] using (Real.tendsto_exp_atBot.comp hw).const_mul (costFactor γ)

namespace Margin

variable (M : Margin L a c h T d γ)
include M

theorem packet_eq (G : Groups u S b) : packet S Level.energy h b =ᵐ[measure] u.out := by
  rw [G.signal_eq]
  exact packet_ae S M.positive M.hh b

theorem finite_observation (B : Band L a c 0) (G : Groups u S b) :
    (1 - lateFactor h d γ ^2 / 2) * ‖packet S Level.energy h b‖^2 ≤
      ∫ t, u.out t^2 ∂dx T := by
  have hs := half_split (M.packet_eq G) M.hT.le
  have hb := tail_integral (M.packet_eq G) M.hT.le (fun _ ht => M.out_bound B G ht)
  rw [mul_pow] at hb
  linarith

theorem absorb (B : Band L a c 0) (G : Groups u S b) (hf : lateFactor h d γ ≤ 1) :
    ‖packet S Level.energy h b‖^2 ≤ 2 * ∫ t, u.out t^2 ∂dx T := by
  have he := pow_le_pow_left₀ (lateFactor_pos M.hγ).le hf 2
  linarith only [M.finite_observation B G,
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖packet S Level.energy h b‖)]

theorem cost_upper (B : Band L a c 0) (ha : Positive L a) (hf : lateFactor h d γ ≤ 1) :
    cost L a c h T ≤ ENNReal.ofReal
      (Real.sqrt (2*L) * B.pref * lateFactor h d γ) := by
  have hl := B.hL
  have hp := B.pref_pos
  have hq : 0 < lateFactor h d γ := lateFactor_pos M.hγ
  rw [cost_le_iff B.hL B.ha (by positivity)]
  intro u
  obtain ⟨S,b,G⟩ := groups_exist B.hL u
  apply (square_cell_upper B.hL.le (u.state_cont B.hL B.ha T) (fun _ hx =>
    M.state_bound B ha G hx)).trans
  rw [mul_pow,mul_pow (Real.sqrt _ * _),mul_pow (Real.sqrt _),
    Real.sq_sqrt (by positivity)]
  have hs := mul_le_mul_of_nonneg_left (M.absorb B G hf)
    (show 0 ≤ L*(lateFactor h d γ*B.pref)^2 by positivity)
  linarith only [hs]

end Margin

end BoundaryControl.Proof.Spectrum
