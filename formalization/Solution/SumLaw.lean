module

public import Solution.ContactTail

/-! Additivity, monotonicity and support detection for nonnegative spectral tests. -/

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


theorem sampled_add (f g : ℝ → ℝ) (S : Finset (Level L a c h)) :
    sampled (fun x => f x+g x) S = sampled f S + sampled g S := by
  simp only [sampled,mul_add,Finset.sum_add_distrib]

theorem sampled_sub (f g : ℝ → ℝ) (S : Finset (Level L a c h)) :
    sampled (fun x => f x-g x) S = sampled f S - sampled g S := by
  simp only [sampled,mul_sub,Finset.sum_sub_distrib]

theorem sampled_le (hh : 0 < h) (hfg : ∀ x, f x ≤ g x) (S : Finset (Level L a c h)) :
    sampled f S ≤ sampled g S :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg _) (weighted_nonneg hh i)

theorem limit_nonneg (hf : ∀ x, 0 ≤ f x)
    (ht : Tendsto (fun p : Stage L a c => sampled f p.set) (stages L a c) (𝓝 r)) :
    0 ≤ r :=
  ge_of_tendsto ht ((stage_h.eventually self_mem_nhdsWithin).mono fun _ hh =>
    sampled_nonneg hh hf _)

theorem limit_le (hfg : ∀ x, f x ≤ g x)
    (hf : Tendsto (fun p : Stage L a c => sampled f p.set) (stages L a c) (𝓝 r))
    (hg : Tendsto (fun p : Stage L a c => sampled g p.set) (stages L a c) (𝓝 s)) :
    r ≤ s :=
  le_of_tendsto_of_tendsto hf hg ((stage_h.eventually self_mem_nhdsWithin).mono
    fun _ hh => sampled_le hh hfg _)

theorem zero_law (L : ℝ) (a c : ℝ → ℝ) : Law L a c (fun _ => 0) := by
  refine ⟨0,?_,?_⟩
  · simp [sampled]
  simp

theorem sum_law (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hl : Law L a c f) (hr' : Law L a c g) : Law L a c (fun x => f x+g x) := by
  obtain ⟨r,hr,h₁⟩ := hl
  obtain ⟨s,hs,h₂⟩ := hr'
  refine ⟨r+s,?_,?_⟩
  · simp_rw [sampled_add]
    exact hr.add hs
  have hz : Function.support (fun x => f x+g x) = Function.support f ∪ Function.support g := by
    apply Subset.antisymm (Function.support_add f g)
    rintro x (hx | hx)
    · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hf x) (Ne.symm hx)) (hg x)).ne'
    exact (add_pos_of_nonneg_of_pos (hf x) (lt_of_le_of_ne (hg x) (Ne.symm hx))).ne'
  have h₃ : 0 < r+s ↔ 0 < r ∨ 0 < s := by
    have := limit_nonneg hf hr
    have := limit_nonneg hg hs
    constructor
    · intro h
      by_contra! hn
      linarith [hn.1,hn.2]
    rintro (h | h) <;> linarith
  rw [h₃,h₁,h₂,hz,union_inter_distrib_right]
  simp only [pos_iff_ne_zero,ne_eq,measure_union_null_iff,not_and_or]

end BoundaryControl.Proof.Endpoint.Distribution
