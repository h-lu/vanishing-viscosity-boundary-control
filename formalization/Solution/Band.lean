module

public import Solution.ShiftedForm
public import Solution.Separation

/-! Uniform bounds for the positive potential on a half-line of spectral shifts. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x z δ : ℝ} {a c u v : ℝ → ℝ}

def root (a : ℝ → ℝ) (z x : ℝ) := Real.sqrt (V a x + z)
def rootInv (a : ℝ → ℝ) (z x : ℝ) := (2 * root a z x)⁻¹
def trace (L : ℝ) (a : ℝ → ℝ) (z : ℝ) := ∫ x, rootInv a z x ∂dx L

theorem root_zero (a : ℝ → ℝ) (x : ℝ) : root a 0 x = p a x := by
  rw [root,add_zero,V,Real.sqrt_sq (p_nonneg _ _)]

theorem trace_zero (L : ℝ) (a : ℝ → ℝ) : 2 * trace L a 0 = tauReal L a := by
  rw [trace,← integral_const_mul,tauReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [rootInv,root_zero,mul_inv_rev]
  ring

theorem V_smooth (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) :
    ContDiffOn ℝ ∞ (V a) (Icc 0 L) :=
  ((ha.pow 2).div_const (2^2 : ℝ)).congr fun x _ => by simp [V,p,div_pow]

theorem W_smooth (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) : ContDiffOn ℝ ∞ (W L a c) (Icc 0 L) :=
  hc.sub (((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hL)).mp ha).2.div_const 2)

theorem root_smooth (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hz : 0 < m L a + z) :
    ContDiffOn ℝ ∞ (root a z) (Icc 0 L) :=
  ((V_smooth ha).add contDiffOn_const).sqrt fun _ hx =>
    (hz.trans_le (add_le_add_left (m_le ha.continuousOn hx) z)).ne'

theorem root_pos (ha : ContinuousOn a (Icc 0 L)) (hz : 0 < m L a + z)
    (hx : x ∈ Icc 0 L) : 0 < root a z x :=
  Real.sqrt_pos_of_pos (hz.trans_le (add_le_add_left (m_le ha hx) z))

theorem rootInv_cont (ha : ContinuousOn a (Icc 0 L)) (hz : 0 < m L a + z) :
    ContinuousOn (rootInv a z) (Icc 0 L) :=
  (continuousOn_const.mul ((cont_V ha).add continuousOn_const).sqrt).inv₀
    fun _ hx => (mul_pos (by norm_num) (root_pos ha hz hx)).ne'

theorem root_deriv (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hz : 0 < m L a + z)
    (hx : x ∈ Ioo 0 L) :
    HasDerivAt (root a z) (D L (V a) x / (2*root a z x)) x :=
  ((D_at ((V_smooth ha).of_le (by simp)) hx).add_const z).sqrt
    (hz.trans_le (add_le_add_left (m_le ha.continuousOn (Ioo_subset_Icc_self hx)) _)).ne'

structure Band (L : ℝ) (a c : ℝ → ℝ) (δ : ℝ) where
  hL : 0 < L
  ha : ContDiffOn ℝ ∞ a (Icc 0 L)
  hc : ContDiffOn ℝ ∞ c (Icc 0 L)
  low : 0 < m L a + δ
  N : ℝ
  one : 1 ≤ N
  W_bound : ∀ x ∈ Icc 0 L, |W L a c x| ≤ N
  V_bound : ∀ x ∈ Icc 0 L, |D L (V a) x| ≤ N

theorem exists_band (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hz : 0 < m L a + δ) :
    Nonempty (Band L a c δ) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (W_cont hL ha hc.continuousOn)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (D_cont hL ((V_smooth ha).of_le (by simp)))
  refine ⟨⟨hL,ha,hc,hz,max 1 (max K M),le_max_left _ _,fun x hx => ?_,fun x hx => ?_⟩⟩
  · exact (Real.norm_eq_abs _).symm.trans_le ((hK _ hx).trans
      (le_max_of_le_right (le_max_left _ _)))
  · exact (Real.norm_eq_abs _).symm.trans_le ((hM _ hx).trans
      (le_max_of_le_right (le_max_right _ _)))

namespace Band

variable (B : Band L a c δ)

def gap (L : ℝ) (a : ℝ → ℝ) (δ : ℝ) := (m L a + δ)/2
def K := B.N / (2 * Real.sqrt (m L a + δ)) + B.N
def C := B.K / gap L a δ

theorem npos : 0 < B.N := zero_lt_one.trans_le B.one
include B in
theorem gap_pos : 0 < gap L a δ := half_pos B.low

theorem kpos : 0 < B.K := add_pos_of_nonneg_of_pos
  (div_nonneg B.npos.le (by positivity)) B.npos

theorem cpos : 0 < B.C := div_pos B.kpos B.gap_pos

include B in
theorem shifted (hz : δ ≤ z) : 0 < m L a + z := B.low.trans_le (add_le_add_right hz _)

include B in
theorem medium (hh : 0 < h) : Medium L a c h := ⟨B.hL,B.ha,B.hc,hh⟩

include B in
theorem eventually_gap : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 L, gap L a δ ≤ Q L a c h x + δ := by
  have he : gap L a δ - δ < m L a := by unfold gap; linarith [B.low]
  filter_upwards [potential_gap B.hL B.ha B.hc he] with h hh x hx
  exact sub_le_iff_le_add.mp (hh x hx)

theorem derivative_bound (hz : δ ≤ z) (hx : x ∈ Icc 0 L) :
    |D L (V a) x / (2 * root a z x)| + |W L a c x| ≤ B.K := by
  have hp := B.low
  have hr := root_pos B.ha.continuousOn (B.shifted hz) hx
  rw [abs_div,abs_of_pos (mul_pos (by norm_num) hr)]
  exact add_le_add
    (div_le_div₀ B.npos.le (B.V_bound _ hx) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (add_le_add (m_le B.ha.continuousOn hx) hz)) (by norm_num)))
    (B.W_bound _ hx)

end Band

end BoundaryControl.Proof.Spectrum
