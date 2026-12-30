module

public import Solution.NetGain

/-! An estimate on the complete signed sum before restoring the physical gauge. -/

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


theorem left_sum_bound (G : Gapped L a c h) (A : SetUp (G.window R) T Ω σ)
    (hK : 0 < K) (hb : KernelBound Ω d T σ K)
    (hd : 1 < d) (hd' : (d-1)*(2*Ω) ≤ Band.gap L a 0) (hσ : 0 < σ)
    (hh : h ≤ 1) (hγ : 0 < γ) (hp : residualCost (G.window R) Ω d σ ≤ r)
    (hm : 2*γ ≤ Ω*(σ-span (G.window R) Ω)/2) (ht : tailBudget G Ω γ x R)
    (hx : x ∈ Icc 0 L) (hz : z.re = 0) :
    ‖sumAt A x z‖ ≤ costFactor γ * (2*K*G.B.pref*Real.exp (2*γ)) *
      Real.exp ((r+P x a)/h) := by
  have hd₁ := decays A hb hK hd hσ hh hx hz
  have h₁ := G.B.pref_pos
  rw [kernel_sum,mul_assoc]
  exact Bend.bound (w := node Ω ∘ Level.energy) hd₁ hd
    (fun i _ => nodes_above G A.hΩ hd' i) hγ (by positivity)
    (net_kernel G A hK hb hd hd' hh hγ hp hm ht hz)

theorem residual_limit (B : Band L a c 0) (hΩ : 0 < Ω) (d σ : ℝ) :
    Tendsto (fun x : Stage L a c => residualCost x.set Ω d σ) (stages L a c)
      (𝓝 (grossLimit L a c Ω Ω + 4*(d-1)*Ω * trace L a 0 - σ*Ω/2)) :=
  ((gross_limit B _ hΩ.le).add ((weight_limit B (le_refl (0:ℝ))).const_mul _)).sub_const _

namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem vertex_choice (B : Band L a c 0)
    (hs : spanLimit L a c Ω < σ) (hε : 0 < ε) :
    ∃ d : ℝ, 1 < d ∧ (d-1)*(2*Ω) ≤ Band.gap L a 0 ∧
      ∀ᶠ x in stages L a c,
        residualCost x.set Ω d σ ≤ baseGain L a c T Ω + loss L a c T Ω + ε := by
  have hv : Continuous (fun d : ℝ => (d-1)*(2*Ω)) := by fun_prop
  have hu : Continuous (fun d : ℝ => 4*(d-1)*Ω * trace L a 0) := by fun_prop
  have hh : ∀ᶠ d in 𝓝[>] (1:ℝ), (d-1)*(2*Ω) ≤ Band.gap L a 0 :=
    hv.continuousWithinAt.tendsto.eventually_le_const (by simpa using B.gap_pos)
  have hh' : ∀ᶠ d in 𝓝[>] (1:ℝ), 4*(d-1)*Ω * trace L a 0 < ε :=
    hu.continuousWithinAt.tendsto.eventually_lt_const (by simpa using hε)
  obtain ⟨d,hd,h₁,h₂⟩ := ((show ∀ᶠ d in 𝓝[>] (1:ℝ), 1 < d from self_mem_nhdsWithin).and
    (hh.and hh')).exists
  refine ⟨d,hd,h₁,(residual_limit B J.hΩ d σ).eventually_le_const ?_⟩
  unfold baseGain loss
  linarith only [h₂,mul_lt_mul_of_pos_right hs J.hΩ,mul_lt_mul_of_pos_right J.high J.hΩ]

theorem spare (B : Band L a c 0) (hs : spanLimit L a c Ω < σ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ x in stages L a c, 2*γ ≤ Ω*(σ-span x.set Ω)/2 := by
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (half_pos (half_pos (mul_pos J.hΩ (sub_pos.mpr hs))))
  exact ⟨γ,hγ,(((span_limit B Ω).const_sub σ).const_mul Ω |>.div_const 2).eventually_const_le
    (by linarith)⟩

end Timing

end BoundaryControl.Proof.Short
