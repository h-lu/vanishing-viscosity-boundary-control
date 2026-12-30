module

public import Solution.PairedProduct

/-! The analytic factor in the slit-plane integral. Its residues are precisely the physical interpolation coefficients. -/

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

variable {σ K : ℝ} {z : ℂ}
open Contour

variable {d σ γ X τ : ℝ} {ζ : ℂ}
open Bend


def slitKernel (A : SetUp S T Ω σ) (x : ℝ) (z ζ : ℂ) :=
  height Ω ζ / ζ * damp ((T-σ)/h) (energy Ω ζ) *
    damp (σ*Ω/(2*h)) ζ * A.G.H.Y (energy Ω ζ) x /
    (A.A.U (height Ω ζ) * smooth (energy Ω ζ)^2 * (energy Ω ζ-z))

variable (A : SetUp S T Ω σ)

theorem kernel_node (x : ℝ) (z : ℂ) (i : Level L a c h) :
    (mass S (node Ω ∘ Level.energy) i:ℂ) * slitKernel A x z (node Ω i.energy) =
      termAt A x z i := by
  have he := A.G.positive i
  have hn := Complex.ofReal_ne_zero.mpr (node_pos A.hΩ he).ne'
  rw [mass,slitKernel,Function.comp_apply,energy_node A.hΩ he,height_node A.hΩ he,termAt,
    Multiplier.source,charge]
  push_cast
  field_simp

theorem kernel_sum (x : ℝ) (z : ℂ) :
    sumAt A x z = ∑ i ∈ S, (mass S (node Ω ∘ Level.energy) i:ℂ) *
      slitKernel A x z (node Ω i.energy) := by
  exact Finset.sum_congr rfl fun i _ => (kernel_node A x z i).symm

theorem kernel_U (hζ : ζ ∈ domain) :
    1/2 ≤ ‖A.A.U (height Ω ζ)‖ :=
  A.M.lower A.A (A.gap.le.trans (height_lower A.hΩ hζ))

theorem slit_diff (x : ℝ) (hz : z.re = 0) :
    DifferentiableOn ℂ (slitKernel A x z) domain := by
  intro ζ hζ
  have hn := Bend.ne_zero hζ
  have hu := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (kernel_U A hζ))
  have hp := Bend.energy_pos A.hΩ hζ
  have he : energy Ω ζ - z ≠ 0 := sub_ne_zero.mpr (fun h => hp.ne' ((congrArg Complex.re h).trans hz))
  have hd : DifferentiableAt ℂ (energy Ω) ζ := by unfold energy; fun_prop
  have hh : DifferentiableAt ℂ (height Ω) ζ := by unfold height; fun_prop
  have h₁ : DifferentiableAt ℂ (fun w => A.G.H.Y (energy Ω w) x) ζ :=
    (A.G.H.Y_entire x _).comp ζ hd
  have h₂ := A.A.U_entire
  have h₃ := smooth_entire
  have h₄ := smooth_ne hp
  apply DifferentiableAt.differentiableWithinAt
  have hv := mul_ne_zero (mul_ne_zero hu (pow_ne_zero 2 h₄)) he
  unfold slitKernel damp
  fun_prop

end BoundaryControl.Proof.Short
