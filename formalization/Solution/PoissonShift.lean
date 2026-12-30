module

public import Solution.PoissonChange

/-! Uniform removal of Poisson smoothing for the varying contact weight. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Average

open Spectrum Turning Short Wave
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {J : Patch L a c} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

namespace Localized

variable (H : Localized J f) (B : Band L a c 0)
include H B


theorem average_limit [l₀.IsCountablyGenerated]
    (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : Tendsto β l₀ (𝓝 x)) :
    Tendsto (fun i => average (width (α i)) (β i) (fun y => f y*damper J.deficit (α i) y) -
      Real.pi*(f (β i)*damper J.deficit (α i) (β i))) l₀ (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := H.bound
  let g i y := f y*damper J.deficit (α i) y
  have hg (i) : Continuous (g i) := (H.damped B _).cont
  have hl (i) (hi : 0 < α i) (y) : |g i y| ≤ K := (H.damped_bound B hi y).trans (h y)
  have hp : ∀ᶠ i in l₀, 0 < α i := ha.eventually self_mem_nhdsWithin
  let G i z := (1+z^2)⁻¹ * (g i (β i+width (α i)*z)-g i (β i))
  have ht : Tendsto (fun i => ∫ z, G i z) l₀ (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => (1+z^2)⁻¹*(K+K)) _ _ (integrable_inv_one_add_sq.mul_const _)
    · filter_upwards with z
      simpa only [mul_zero] using! (H.shift B ha hb z).const_mul (1+z^2)⁻¹
    · filter_upwards with i
      exact (show Continuous (G i) by
        have := hg i
        unfold G
        fun_prop (disch := intro x; positivity)).aestronglyMeasurable
    filter_upwards [hp] with i hi
    filter_upwards with z
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < (1+z^2)⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (hl _ hi _) (hl _ hi _))) (by positivity)
  rw [integral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hp] with i hi
  unfold G
  simp only [mul_sub]
  rw [integral_sub (average_int (hg i) (hl i hi) _ _)
    (integrable_inv_one_add_sq.mul_const _),integral_mul_const,integral_univ_inv_one_add_sq]
  rfl

theorem average_uniform (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∈ Icc J.l J.r,
      |average (width h) E (fun x => f x*damper J.deficit h x) -
        Real.pi*(f E*damper J.deficit h E)| ≤ ε := by
  apply compact_eventually isCompact_Icc
  intro x hx
  have ht := H.average_limit B (tendsto_fst (g := 𝓝[Icc J.l J.r] x))
    (tendsto_snd.mono_right nhdsWithin_le_nhds)
  exact ht.abs.eventually_le_const (by simpa)

end Localized

end BoundaryControl.Proof.Endpoint.Average
