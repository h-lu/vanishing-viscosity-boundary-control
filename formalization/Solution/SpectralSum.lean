module

public import Solution.FormDensity
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Unweighted normalized eigenfunctions form a countable family. Diagonal sums use extended nonnegative integrals before any trace estimate. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

def Level.data (i : Level L a c h) : Data L := (memLp_dx i.cont).toLp _

theorem Level.inner (i j : Level L a c h) : inner ℝ i.data j.data = pair L i.φ j.φ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_dx i.cont).coeFn_toLp,(memLp_dx j.cont).coeFn_toLp]
    with x hi hj
  rw [Real.inner_apply,Level.data,Level.data,hi,hj]

theorem countable (H : Medium L a c h) : Countable (Level L a c h) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq (Data L)
  choose k hk using fun i : Level L a c h =>
    hf.exists_dist_lt i.data (show 0 < (1:ℝ)/2 by norm_num)
  apply Function.Injective.countable (f := k)
  intro i j he
  by_contra hn
  have hs : dist i.data j.data ^ 2 = 2 := by
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,i.inner,j.inner,i.inner,i.norm,j.norm,i.off j H hn]
    norm_num
  have hd : dist i.data j.data < 1 := by
    have hh := hk i
    rw [he] at hh
    linarith [dist_triangle_right i.data j.data (f (k j)),hk j]
  nlinarith [dist_nonneg (x := i.data) (y := j.data)]

def density (L : ℝ) (a c : ℝ → ℝ) (h x : ℝ) : ℝ≥0∞ :=
  ⨆ S : Finset (Level L a c h), ENNReal.ofReal (diag S x)

theorem density_meas (H : Medium L a c h) :
    AEMeasurable (density L a c h) (dx L) := by
  have := countable H
  exact AEMeasurable.iSup fun S =>
    (integrable_dx (diag_cont S)).aemeasurable.ennreal_ofReal

theorem trace_identity (H : Medium L a c h) (hp : ∀ i : Level L a c h, 0 < i.energy) :
    (∫⁻ x, density L a c h x ∂dx L) =
      ⨆ S : Finset (Level L a c h), ENNReal.ofReal (mass S) := by
  classical
  have := countable H
  let f := fun S : Finset (Level L a c h) => fun x => ENNReal.ofReal (diag S x)
  have hm : Monotone f := by
    intro S R hs x
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg hs
      fun i _ _ => mul_nonneg (div_nonneg H.hh.le (hp i).le) (sq_nonneg _))
  have hf (S) : AEMeasurable (f S) (dx L) :=
    (integrable_dx (diag_cont S)).aemeasurable.ennreal_ofReal
  unfold density
  rw [lintegral_iSup_directed hf hm.directed_le]
  apply iSup_congr
  intro S
  rw [← diag_mass,ofReal_integral_eq_lintegral_ofReal (integrable_dx (diag_cont S))]
  exact Eventually.of_forall fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg H.hh.le (hp i).le) (sq_nonneg _)

theorem potential_gap (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) {μ : ℝ} (hμ : μ < m L a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Icc 0 L, μ ≤ Q L a c h x := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (W_cont hL ha hc.continuousOn)
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, μ + h*K < m L a :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
      (gt_mem_nhds (by simpa using hμ))
  filter_upwards [self_mem_nhdsWithin, hs] with h (hh : 0 < h) hh'
  intro x hx
  have hl := hK x hx
  rw [Real.norm_eq_abs] at hl
  unfold Q
  linarith [m_le ha.continuousOn hx,mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hh.le]

theorem energy_gap (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) {μ : ℝ} (hμ : μ < m L a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : Level L a c h, μ ≤ i.energy := by
  filter_upwards [self_mem_nhdsWithin,potential_gap hL ha hc hμ] with h (hh : 0 < h) hp i
  exact i.energy_lower ⟨hL,ha,hc,hh⟩ hp

end BoundaryControl.Proof.Spectrum
