module

public import Solution.LastZero

/-! Matching upper and lower exponential enclosures for a degenerate drift with a nonpositive suffix. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {y : ℝ}


namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem prefix_le_peak (B : Band L a c 0) (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L)
    (hz : b y = 0) (hn : ∀ t ∈ Icc y L, b t ≤ 0) :
    baseGain L a c T Ω + offset a b y ≤ peak L a c T Ω - F b L + (μ*T + L*Real.sqrt μ) := by
  have hp := J.peak_le B (H.at_zero hy hz).2
  have hg := (J.gain_inc B le_rfl H.hm).1
  rw [gain_zero J.hΩ.le] at hg
  unfold action at hp
  unfold offset
  linarith only [hp,hg,H.d_le hy hz,H.suffix_minus hy hn]

theorem suffix_estimate (B : Band L a c 0) (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L)
    (hz : b y = 0) (hn : ∀ t ∈ Icc y L, b t ≤ 0) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 L,
      ∃ t : ℝ, pointBound L a c h T x (Real.exp (t/h)) ∧
        t-F b x ≤ peak L a c T Ω - F b L + (μ*T + L*Real.sqrt μ) + 2*loss L a c T Ω + ε := by
  filter_upwards [J.left_point B hε,J.right_point B hε] with h hl hr x hx
  rcases le_total x y with hs|hs
  · refine ⟨_,hl _ hx,?_⟩
    have hp := J.prefix_le_peak B H hy hz hn
    have hu := H.offset_mono hx hy hs
    unfold offset at hu hp
    linarith only [hu,hp]
  refine ⟨_,hr _ hx,?_⟩
  have hp := H.suffix_minus hx (fun t ht => hn t ⟨hs.trans ht.1,ht.2⟩)
  linarith only [hp,mul_nonneg H.hm J.ht.le]

end Timing

theorem nonpositive_end (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hy : y ∈ Icc 0 L) (hz : b y = 0)
    (hn : ∀ t ∈ Icc y L, b t ≤ 0) (ht : 0 < T) :
    ∃ r, ExponentialRate L b f T r := by
  have hm := (m_zero_iff hL hb.continuousOn).mpr ⟨y,hy,hz⟩
  apply rate_exists
  intro ε hε
  have h₁ : 0 < ε/6 := by positivity
  obtain ⟨μ,a,c,H,he,hs⟩ := small_shift hL hb hf hm T h₁
  obtain ⟨B⟩ := H.band
  obtain ⟨Ω,J,hq,_⟩ := timing_choice B ht hs.le h₁
  refine ⟨peak L a c T Ω - F b L,(J.right_lower B H hε).and ?_⟩
  exact rate_of_points H (by linarith [mul_nonneg hL.le (Real.sqrt_nonneg μ)])
    (J.suffix_estimate B H hy hz hn h₁)

end BoundaryControl.Proof.Short
