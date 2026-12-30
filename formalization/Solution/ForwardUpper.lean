module

public import Solution.SharpGain

/-! The exact exponential upper rate for positive drift, with the infimum taken only over the open spectral gap. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


open HalfLine Contour

variable {u : Modes L a c h} {b : Level L a c h → ℝ}

def upperFactor (L : ℝ) (a : ℝ → ℝ) (T d ε h : ℝ) :=
  costFactor (T-(speed L a d+ε)) * Real.exp ((objective L a T d + ε)/h)

theorem sharp_state (B : Band L a c 0) (ha : Positive L a)
    (hd : d ∈ Ioo 0 (m L a)) (hT : 0 < T) (he : speed L a d+ε < T)
    (hh : 0 < h) (hs : h ≤ d) (hg : ∀ i : Level L a c h, d < i.energy)
    (hb : ∀ {y z}, Ray d y z → h * gainSum S z ≤ phase L a d + ε +
      y*(speed L a d + ε - correction L a y))
    (g : Groups u S b) (hx : x ∈ Icc 0 L) :
    |u.state T x| ≤ upperFactor L a T d ε h * B.pref * ‖packet S Level.energy h b‖ := by
  let H := B.medium hh
  let f := fun z => damp (T/h) z * H.Y z x
  have hf : Decays f := damp_growth (div_pos hT hh) (H.Y_entire x)
    (fun _ hε => by
      obtain ⟨C,hC⟩ := H.growth hε
      exact ⟨C,fun z => hC _ x hx⟩)
  let γ := T-(speed L a d+ε)
  let C := B.pref / Real.exp (-F a x/h) * Real.exp ((objective L a T d+ε)/h) *
    ‖packet S Level.energy h b‖
  have hp := B.pref_pos
  have h₀ : 0 ≤ C := by unfold C; positivity
  have h₁ {y : ℝ} {z : ℂ} (r : Ray d y z) :
      h * ‖f z * cauchy S Level.energy b z‖ ≤ C * Real.exp (-γ*y/h) := by
    have hc := cauchy_bound (fun i => hd.1.trans (hg i)) (energy_injective L a c h)
      hh r.re_pos (S := S) (fun i _ => r.ne (hg i)) b
    have ht : 1 ≤ Real.sqrt (2*(z.re/h)) := by
      rw [Real.one_le_sqrt,r.re,← mul_div_assoc,le_div_iff₀ hh]
      linarith [hd.1,r.hy]
    have h₂ : h*‖cauchy S Level.energy b z‖ ≤
        Real.exp ((phase L a d+ε+y*(speed L a d+ε-correction L a y))/h) *
        ‖packet S Level.energy h b‖ :=
      hc.trans (mul_le_mul (Real.exp_le_exp.mpr ((le_div_iff₀' hh).mpr (hb r)))
        (div_le_self (norm_nonneg _) ht) (by positivity) (Real.exp_pos _).le)
    have h₃ : ‖H.Y z x‖ ≤ B.pref / Real.exp (-F a x/h) * Real.exp (y*correction L a y/h) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp _)]
      exact B.Y_simple ha hh r hd.2.le hx
    rw [norm_mul,mul_left_comm]
    have h₄ : ‖f z‖ ≤ Real.exp (-(d+y)*(T/h)) *
        (B.pref / Real.exp (-F a x/h) * Real.exp (y*correction L a y/h)) := by
      rw [show f z = _ from rfl,norm_mul,damp_norm,r.re]
      exact mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
    apply (mul_le_mul h₄ h₂ (by positivity) (by positivity)).trans_eq
    unfold C
    rw [show (phase L a d+ε+y*(speed L a d+ε-correction L a y))/h =
      (objective L a T d+ε)/h + (-γ*y/h) -
        (-(d+y)*(T/h) + y*correction L a y/h) by unfold objective γ; ring,
      Real.exp_sub,Real.exp_add,Real.exp_add]
    field_simp
  have hw := wing_estimate hf hd.1 (fun i _ => hg i) hh (sub_pos.mpr he) h₀ h₁
  rw [← Real.norm_eq_abs,← Complex.norm_real,g.state_eq H T hx,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans_eq
  unfold C upperFactor
  field_simp

theorem cost_bound (B : Band L a c 0) (ha : Positive L a)
    (hd : d ∈ Ioo 0 (m L a)) (hε : 0 < ε) (he : speed L a d + ε < T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), cost L a c h T ≤ ENNReal.ofReal
      (Real.sqrt (2*L) * B.pref * upperFactor L a T d ε h) := by
  have hT := (add_pos_of_nonneg_of_pos (speed_nonneg _ _ _) hε).trans he
  have ht : tauReal L a < T := by
    rw [← speed_zero]
    exact (speed_lt B.hL B.ha.continuousOn le_rfl hd.1 hd.2).trans
      ((lt_add_of_pos_right _ hε).trans he)
  obtain ⟨d',γ,hd',hγ,hm⟩ := margin_exists B ht
  obtain ⟨D,hD,hD'⟩ := exists_between hd.2
  filter_upwards [hm,(lateFactor_zero hd' hγ).eventually_le_const zero_lt_one,
    sharp_estimates B hd hε,energy_gap B.hL B.ha B.hc hD',
    (eventually_lt_nhds hd.1).filter_mono nhdsWithin_le_nhds] with h mh hf hb hg hs
  have hh := mh.hh
  have hl := B.hL
  have hp := B.pref_pos
  have hu : 0 < upperFactor L a T d ε h := mul_pos (costFactor_pos (sub_pos.mpr he))
    (Real.exp_pos _)
  rw [cost_le_iff B.hL B.ha (by positivity)]
  intro u
  obtain ⟨S,b,g⟩ := groups_exist B.hL u
  apply (square_cell_upper B.hL.le (u.state_cont B.hL B.ha T) (fun _ hx =>
    sharp_state B ha hd hT he hh hs.le (fun i => hD.trans_le (hg i)) (hb S) g hx)).trans
  rw [mul_pow,mul_pow (Real.sqrt _ * _),mul_pow (Real.sqrt _),
    Real.sq_sqrt (by positivity)]
  have hm' := mul_le_mul_of_nonneg_left (mh.absorb B g hf)
    (show 0 ≤ L*(upperFactor L a T d ε h * B.pref)^2 by positivity)
  linarith only [hm']

theorem upper (B : Band L a c 0) (ha : Positive L a)
    (ht : tauReal L a < T) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), cost L a c h T ≤ ENNReal.ofReal
      (Real.exp ((rate L a T+ε)/h)) := by
  obtain ⟨d,hd,hs,hr⟩ := choose_tilt B.hL B.ha.continuousOn B.m_pos ht hε
  obtain ⟨η,hη,hm⟩ := exists_between (lt_min (sub_pos.mpr hs) (sub_pos.mpr hr))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hm
  have he : speed L a d + η < T := by linarith
  have hg := exp_gap (show objective L a T d+η < rate L a T+ε by linarith)
    zero_lt_one (Real.sqrt (2*L)*B.pref*costFactor (T-(speed L a d+η)))
  filter_upwards [hg,cost_bound B ha hd hη he] with h h₃ h₄
  apply h₄.trans
  apply ENNReal.ofReal_le_ofReal
  rw [upperFactor,← mul_assoc,← one_mul (Real.exp ((rate L a T+ε)/h))]
  exact h₃.le

end BoundaryControl.Proof.Spectrum.Forward
