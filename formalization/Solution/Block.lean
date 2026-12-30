module

public import Solution.ForwardUpper

/-! Finite Hilbert space inequalities for a multiplier on real exponentials and its divided difference. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine.Tilt

variable {ι κ : Type} {A : Finset ι} {r b : ι → ℝ} {S : Finset κ} {w : κ → ℝ}
variable {u v a d s t h : ℝ} {F G : ℝ → ℝ}


def synth (A : Finset ι) (r b : ι → ℝ) := ∑ i ∈ A, b i • kernel (r i)
def scaled (r b : ι → ℝ) (F : ℝ → ℝ) (i : ι) := b i * F (r i)
def divided (A : Finset ι) (r b : ι → ℝ) (F : ℝ → ℝ) (v : ℝ) :=
  ∑ i ∈ A, b i * ((F (r i)-F v)/(r i-v))

def Contractive (F : ℝ → ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ (A : Finset ι) (r b : ι → ℝ), (∀ i ∈ A, 0 < r i) →
    ∀ v : ℝ, 0 < v → ∀ u : ℝ, (u = 0 ∨ ∀ i ∈ A, r i ≠ v) →
    ‖synth A r (scaled r b F)‖^2 + 2*u*divided A r b F v + (u*F v)^2/(2*v) ≤
    ‖synth A r b‖^2 + u^2/(2*v)

theorem identity : Contractive (fun _ => 1) := by
  intro ι A r b hr v hv u hu
  simp [synth,scaled,divided]

theorem Contractive.mul (hf : Contractive F) (hg : Contractive G) :
    Contractive (fun s => F s * G s) := by
  intro ι A r b hr v hv u hu
  have h₁ := hg A r (scaled r b F) hr v hv u hu
  have h₂ := hf A r b hr v hv (u*G v)
    (hu.imp (fun h => by rw [h,zero_mul]) id)
  have he : scaled r (scaled r b F) G = scaled r b (fun s => F s * G s) :=
    funext fun i => mul_assoc _ _ _
  have hd : divided A r b (fun s => F s * G s) v =
      divided A r (scaled r b F) G v + G v * divided A r b F v := by
    rw [divided,divided,divided,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold scaled; ring
  rw [he] at h₁
  rw [hd,show u*(F v*G v) = u*G v*F v by ring]
  linarith only [h₁,h₂]

theorem Contractive.norm (hf : Contractive F) (A : Finset ι) (r b : ι → ℝ)
    (hr : ∀ i ∈ A, 0 < r i) :
    ‖synth A r (scaled r b F)‖ ≤ ‖synth A r b‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa using hf A r b hr 1 zero_lt_one 0 (.inl rfl)

theorem Contractive.remainder (hf : Contractive F) (A : Finset ι) (r b : ι → ℝ)
    (hr : ∀ i ∈ A, 0 < r i) (hv : 0 < v) (hne : ∀ i ∈ A, r i ≠ v)
    {y : Space} (he : y = synth A r b)
    (hm : ∀ i ∈ A, inner ℝ (kernel (r i)) y = (F (r i)-F v)/(r i-v)) :
    ‖y‖^2 ≤ 1/(2*v) := by
  have hi : divided A r b F v = ‖y‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv => rhs; lhs; rw [he,synth]
    rw [sum_inner]
    exact Finset.sum_congr rfl (fun i h => by rw [real_inner_smul_left,hm i h])
  have h₁ := hf A r b hr v hv 1 (.inr hne)
  rw [hi,← he] at h₁
  linarith only [h₁,sq_nonneg ‖synth A r (scaled r b F)‖,
    show 0 ≤ (1*F v)^2/(2*v) by positivity]

end BoundaryControl.Proof.HalfLine.Tilt
