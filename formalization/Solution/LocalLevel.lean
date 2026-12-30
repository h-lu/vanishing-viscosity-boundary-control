module

public import Solution.Residual

/-! A mode with polynomial amplitude on the support of a localized trial. The argument uses no counting asymptotic or level spacing. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K t r s y : ℝ} {f g : ℝ → ℝ}


def testMass (L : ℝ) (f : ℝ → ℝ) := ∫ x, |f x| ∂dx L

theorem pair_test_le (i : Level L a c h) (hf : ContinuousOn f (Icc 0 L))
    (hb : ∀ x ∈ Icc 0 L, f x ≠ 0 → |i.φ x| ≤ h) :
    |pair L i.φ f| ≤ h * testMass L f := by
  rw [testMass,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (integrable_dx (i.cont.mul hf).abs)
    ((integrable_dx hf.abs).const_mul _)
  filter_upwards [ae_Icc L] with t ht
  simp only [Pi.mul_apply,abs_mul]
  by_cases hz : f t = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (hb t ht hz) (abs_nonneg _)

def localError (L E δ : ℝ) (f : ℝ → ℝ) (h : ℝ) :=
  δ^2 * h * (E+δ) * (testMass L f)^2

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


include G in
theorem outside_estimate (hd : 0 < δ) (he : 0 < E)
    (hf : ContDiff ℝ 2 f) (hl : f 0 = 0) (hr : f L = 0)
    (i : Level L a c h) (hb : |i.energy-E| < δ →
      ∀ x ∈ Icc 0 L, f x ≠ 0 → |i.φ x| ≤ h) :
    δ^2 * pair L i.φ f ^2 ≤ pair L i.φ (residual L a c h E f)^2 +
      localError L E δ f h * (h/i.energy) := by
  rw [residual_coord G.H G.B hf hl hr,mul_pow]
  have hh := G.hh
  have hi := G.positive i
  by_cases hw : |i.energy-E| < δ
  · apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hu := pair_test_le i hf.continuous.continuousOn (hb hw)
    have he' := le_trans (le_abs_self _) hw.le
    have hk : i.energy ≤ E+δ := by linarith
    have ht := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at ht
    apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
    rw [localError,← mul_div_assoc,le_div_iff₀ hi]
    linarith only [mul_le_mul_of_nonneg_left hk
      (show 0 ≤ δ^2 * (h*testMass L f)^2 from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply le_add_of_le_of_nonneg _ (by unfold localError; positivity)
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by rw [abs_of_pos hd]; exact le_of_not_gt hw)) (sq_nonneg _)

theorem mass_estimate (hh : h ≤ 1) (hd : 0 < δ) (he : 0 < E)
    (hf : ContDiff ℝ 2 f) (hl : f 0 = 0) (hr : f L = 0)
    (hb : ∀ i : Level L a c h, |i.energy-E| < δ →
      ∀ x ∈ Icc 0 L, f x ≠ 0 → |i.φ x| ≤ h) :
    δ^2 * pair L f f ≤ pair L (residual L a c h E f) (residual L a c h E f) +
      localError L E δ f h * G.B.traceBudget := by
  have hn : 0 ≤ localError L E δ f h := by
    have := G.hh
    unfold localError
    positivity
  have h₁ := (G.H.parseval hf.continuous.continuousOn).mul_left (δ^2)
  have h₂ : Tendsto (fun S : Finset (Level L a c h) =>
      ∑ i ∈ S, pair L i.φ (residual L a c h E f)^2) atTop
      (𝓝 (pair L (residual L a c h E f) (residual L a c h E f))) :=
    G.H.parseval (residual_cont G.B hf h E)
  refine le_of_tendsto_of_tendsto' h₁ (h₂.add_const _) ?_
  intro S
  apply (Finset.sum_le_sum (s := S)
    (fun i _ => G.outside_estimate hd he hf hl hr i (hb i))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (G.trace_budget hh S) hn)

end Gapped

theorem local_level (B : Band L a c 0) (hd : 0 < δ) (he : 0 < E)
    (hf : ContDiff ℝ 2 f) (hl : f 0 = 0) (hr : f L = 0) (hn : 0 < pair L f f)
    (hs : ∀ x ∈ Icc 0 L, f x ≠ 0 → |V a x-E| < δ/2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ i : Level L a c h, |i.energy-E| < δ ∧
      ∃ x ∈ Icc 0 L, f x ≠ 0 ∧ h < |i.φ x| := by
  have hc : Continuous (fun h => pair L (residual L a c h E f) (residual L a c h E f) +
      localError L E δ f h * B.traceBudget) :=
    (residual_pair B hf E).add (by unfold localError; fun_prop)
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), pair L (residual L a c h E f) (residual L a c h E f) +
      localError L E δ f h * B.traceBudget < δ^2 * pair L f f := by
    refine hc.continuousWithinAt (gt_mem_nhds ?_)
    simp only [localError,mul_zero,zero_mul,add_zero]
    exact (residual_initial B hf hd hs).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (half_lt_self hd) (half_pos hd).le
        (by decide)) hn)
  filter_upwards [ht,self_mem_nhdsWithin,B.eventually_gap,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h hm (hh : 0 < h) hq hh'
  let G : Gapped L a c h := ⟨B,hh,hq⟩
  by_contra! hb
  exact hm.not_ge (G.mass_estimate hh'.le hd he hf hl hr hb)

end BoundaryControl.Proof.Spectrum
