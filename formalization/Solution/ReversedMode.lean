module

public import Solution.ModelDecay

/-! The true reversed eigenfunction with unit velocity, before and after the change of spatial scale. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Rescale

open Spectrum Turning Short Edge Distribution HalfLine
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {v₁ v₂ q₁ q₂ u₁ u₂ : ℝ → ℝ}


def back (i : Level L a c h) (x : ℝ) := i.rightFlux⁻¹ * -i.φ (L-x)
def speedBack (i : Level L a c h) (x : ℝ) := i.rightFlux⁻¹ * (h*D L i.φ (L-x))
def endQ (i : Level L a c h) (x : ℝ) := Q L a c h (L-x)-i.energy

theorem back_flow (H : Medium L a c h) (i : Level L a c h) :
    Flow L h (endQ i) (back i) (speedBack i) :=
  (i.flow H).rev.scale _

theorem back_zero (i : Level L a c h) : back i 0 = 0 := by simp [back,i.right]
theorem speed_zero (G : Gapped L a c h) (i : Level L a c h) : speedBack i 0 = 1 := by
  rw [speedBack,sub_zero,← Level.rightFlux,inv_mul_cancel₀ (G.right_ne i)]

theorem back_scaled (H : Medium L a c h) (i : Level L a c h) :
    Flow (L/h) 1 (fun t => endQ i (h*t)) (fun t => back i (h*t)) (fun t => speedBack i (h*t)) := by
  have U := back_flow H i
  have hh := H.hh
  refine ⟨Amplitude.scale_cont hh U.uc,Amplitude.scale_cont hh U.vc,?_,?_⟩
  · intro t ht
    have he := (U.du _ (Amplitude.scale_in hh ht)).comp t ((hasDerivAt_id' t).const_mul h)
    simpa only [mul_one,div_one,div_mul_cancel₀ _ hh.ne',Function.comp_apply] using! he
  intro t ht
  have he := (U.dv _ (Amplitude.scale_in hh ht)).comp t ((hasDerivAt_id' t).const_mul h)
  simpa only [mul_one,div_one,div_mul_cancel₀ _ hh.ne',Function.comp_apply] using! he

def loss (L h : ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-((∫ x in (0:ℝ)..h*t, p a (L-x))/h))

def scaled (i : Level L a c h) (t : ℝ) := loss L h a t * back i (h*t)

theorem scaled_zero (i : Level L a c h) : scaled i 0 = 0 := by
  rw [scaled,mul_zero,back_zero,mul_zero]

end BoundaryControl.Proof.Endpoint.Rescale
