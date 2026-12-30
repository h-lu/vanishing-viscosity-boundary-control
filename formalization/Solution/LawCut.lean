module

public import Solution.SumLaw

/-! Combining regular tests by continuous cutoffs, without a regularity hypothesis on the contact set. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Distribution

open Spectrum Turning Short Wave Average Edge
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {U W₀ : Set ℝ}


def Cut (L : ℝ) (a c : ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∃ b : ℝ → ℝ, Continuous b ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧
    (∀ x ∈ K, ∀ᶠ y in 𝓝 x, b y = 1) ∧
    ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → Law L a c (fun x => b x*f x)

theorem cut_empty : Cut L a c ∅ := by
  refine ⟨fun _ => 0,continuous_const,fun _ => ⟨le_rfl,zero_le_one⟩,by simp,fun f _ _ => ?_⟩
  simpa only [zero_mul] using zero_law L a c

theorem cut_mono (h : U ⊆ W₀) (h' : Cut L a c W₀) : Cut L a c U := by
  obtain ⟨b,hb,hc,he,hf⟩ := h'
  exact ⟨b,hb,hc,fun _ hx => he _ (h hx),hf⟩

theorem cut_union (hl : Cut L a c U) (hr : Cut L a c W₀) : Cut L a c (U ∪ W₀) := by
  obtain ⟨b,hb,hc,he,hf⟩ := hl
  obtain ⟨d,hd,hs,ht,hg⟩ := hr
  let u x := b x + d x*(1-b x)
  have hu (x) : 0 ≤ 1-b x := sub_nonneg.mpr (hc x).2
  refine ⟨u,by unfold u; fun_prop,fun x => ⟨add_nonneg (hc _).1
    (mul_nonneg (hs _).1 (hu _)),?_⟩,?_,?_⟩
  · unfold u
    linarith only [mul_le_mul_of_nonneg_right (hs x).2 (hu x)]
  · rintro x (hx|hx)
    · filter_upwards [he _ hx] with y hy
      simp [u,hy]
    filter_upwards [ht _ hx] with y hy
    simp [u,hy]
  intro f hi hn
  have ha := sum_law (fun x => mul_nonneg (hc x).1 (hn x))
    (fun x => mul_nonneg (hs x).1 (mul_nonneg (hu x) (hn x))) (hf f hi hn)
    (hg _ ((continuous_const.sub hb).fun_mul hi) (fun x => mul_nonneg (hu x) (hn x)))
  rw [show (fun x => u x*f x) = fun x => b x*f x+d x*((1-b x)*f x) by
    ext x; unfold u; ring]
  exact ha

end BoundaryControl.Proof.Endpoint.Distribution
