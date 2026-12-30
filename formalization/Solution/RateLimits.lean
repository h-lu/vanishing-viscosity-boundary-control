module

public import Solution.Reaction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Filter conversions, strict implications for the true extended cost, and invariance of its exponential rate under a fixed upward reaction shift. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T r κ : ℝ} {a c c' : ℝ → ℝ}

theorem finite_positive {r : ℝ} (law : ExponentialRate L a c T r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < cost L a c ε T ∧ cost L a c ε T < ⊤ := by
  exact (law 1 zero_lt_one).mono fun _ b =>
    ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) b.1,
      lt_of_le_of_lt b.2 ENNReal.ofReal_lt_top⟩

-- Guard both conversions to reals. The two exponential inequalities at each
-- tolerance recover exactly the finite signed log limit used in (3.6).
theorem rate_iff_log (r : ℝ) :
    ExponentialRate L a c T r ↔
      (∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < cost L a c h T ∧ cost L a c h T < ⊤) ∧
      Tendsto (fun h => h * Real.log (cost L a c h T).toReal) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have convertBounds (x ε : ℝ) (hx : 0 < x) (u : ℝ≥0∞) (hu : 0 < u ∧ u < ⊤) :
      (ENNReal.ofReal (Real.exp ((r-ε)/x)) ≤ u ∧ u ≤ ENNReal.ofReal (Real.exp ((r+ε)/x))) ↔
      r - ε ≤ x * Real.log u.toReal ∧ x * Real.log u.toReal ≤ r + ε := by
    have pu := ENNReal.toReal_pos hu.1.ne' hu.2.ne
    rw [ENNReal.ofReal_le_iff_le_toReal hu.2.ne,
      ENNReal.le_ofReal_iff_toReal_le hu.2.ne (Real.exp_pos _).le,
      ← Real.le_log_iff_exp_le pu, ← Real.log_le_iff_le_exp pu,
      div_le_iff₀' hx, le_div_iff₀' hx]
  constructor
  · intro law
    refine ⟨finite_positive law, Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    filter_upwards [pos, finite_positive law, law (ε/2) (half_pos hε)] with x hx hu b
    obtain ⟨lo, hi⟩ := (convertBounds x (ε/2) hx _ hu).mp b
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rintro ⟨ok, lim⟩ ε hε
    filter_upwards [pos, ok, Metric.tendsto_nhds.mp lim ε hε] with x hx hu b
    rw [Real.dist_eq, abs_lt] at b
    apply (convertBounds x ε hx _ hu).mpr
    constructor <;> linarith


theorem growth_limit (hr : 0 < r) (he : ExponentialRate L a c T r) :
    Tendsto (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
  have hh : Tendsto (fun h : ℝ => (r-r/2)/h) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [div_eq_mul_inv (r-r/2)]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith)
  exact tendsto_nhds_top_mono
    (ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp hh))
    ((he (r/2) (half_pos hr)).mono fun _ h => h.1)

theorem decay_limit (hr : r < 0) (he : ExponentialRate L a c T r) :
    Tendsto (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => (r+(-r/2))/h) (𝓝[>] (0 : ℝ)) atBot := by
    simp_rw [div_eq_mul_inv (r+(-r/2))]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
  have hm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp hh)
  rw [ENNReal.ofReal_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun _ => bot_le) ((he (-r/2) (by linarith)).mono fun _ h => h.2)

theorem time_le_of_finite {K : ℝ≥0∞} (hT : 0 < T) (hK : K < ⊤)
    (h : Tendsto (fun ε => cost L a c ε T) (𝓝[>] (0 : ℝ)) (𝓝 K)) :
    uniformTime L a c ≤ ENNReal.ofReal T :=
  sInf_le ⟨T, ⟨hT, h.limsup_eq.trans_lt hK⟩, rfl⟩

theorem finite_limsup_after (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hT : 0 < T)
    (hu : uniformTime L a c < ENNReal.ofReal T) :
    limsup (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) < ⊤ := by
  obtain ⟨_, ⟨s, ⟨hs, hb⟩, rfl⟩, ht⟩ := sInf_lt_iff.mp hu
  have hst := (ENNReal.ofReal_lt_ofReal_iff hT).mp ht
  exact lt_of_le_of_lt (limsup_le_limsup (Eventually.of_forall
    fun _ => cost_antitone hL ha hs.le hst.le)) hb

theorem time_ge_of_growth (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hT : 0 < T)
    (hr : 0 < r) (he : ExponentialRate L a c T r) : ENNReal.ofReal T ≤ uniformTime L a c := by
  by_contra! hu
  exact (finite_limsup_after hL ha hT hu).ne (growth_limit hr he).limsup_eq

theorem time_le_of_decay (hT : 0 < T) (hr : r < 0) (he : ExponentialRate L a c T r) :
    uniformTime L a c ≤ ENNReal.ofReal T :=
  time_le_of_finite hT ENNReal.zero_lt_top (decay_limit hr he)

theorem transfer_rate (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hκ : 0 ≤ κ) (hc : ∀ x ∈ Ioo 0 L, c' x = c x + κ)
    (law : ExponentialRate L a c' T r) : ExponentialRate L a c T r := by
  intro ε hε
  have ht : ∀ᶠ h : ℝ in 𝓝[>] 0, κ*T*h < ε/2 := by
    have hc' : Continuous (fun h => κ*T*h) := continuous_const.mul continuous_id
    exact hc'.continuousWithinAt (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [self_mem_nhdsWithin, ht, law _ (half_pos hε)] with h (hh : 0 < h) hk hb
  obtain ⟨hd, hu⟩ := cost_shift (T := T) hL hh ha hκ hc
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (hb.1.trans hu)
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  · calc
      _ = ENNReal.ofReal (Real.exp (κ*T)) *
          (ENNReal.ofReal (Real.exp (-κ*T)) * cost L a c h T) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
              neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (κ*T)) * ENNReal.ofReal (Real.exp ((r+ε/2)/h)) :=
        mul_le_mul_right (hd.trans hb.2) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.exp_le_exp, le_div_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
        linarith

end BoundaryControl.Proof
