module

public import Solution.CriticalSplit

/-! Reduction of the exact cost to the two scaled energies tested on finite reflected packets. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}

variable {f : ℂ → ℂ} {modes : Modes L a c h}


def tests : Submodule ℝ HalfLine.Space := Submodule.span ℝ (kernel '' Ioi 0)

theorem kernel_test (hs : 0 < s) : kernel s ∈ tests :=
  Submodule.subset_span ⟨s,hs,rfl⟩

theorem tests_rep (hg : g ∈ tests) :
    ∃ (n : ℕ) (v b : Fin n → ℝ), (∀ i, 0 < v i) ∧ (∑ i, b i • kernel (v i)) = g := by
  obtain ⟨n,b,f,hf⟩ := Submodule.mem_span_set'.mp hg
  have hv (i : Fin n) : ∃ s : ℝ, 0 < s ∧ kernel s = ↑(f i) := (f i).property
  choose v hh he using hv
  exact ⟨n,v,b,hh,by simp_rw [he]; exact hf⟩

namespace Scaling
variable (D : Scaling L a c)


def passes (p : Stage L a c) (K : ℝ) (g : HalfLine.Space) : Prop :=
  power (D.spaceKernel p) g ≤ a 0 * K^2 * (‖g‖^2-power (D.timeKernel p) g)

namespace Frame
variable {D : Scaling L a c} (H : D.Frame S)
include H

theorem input_mem (b : Level L a c h → ℝ) : D.input S b ∈ tests := by
  apply tests.sum_mem
  intro i _
  apply tests.smul_mem
  apply tests.sum_mem
  exact fun j _ => tests.smul_mem _ (kernel_test (div_pos (H.gap.some.positive j) (D.vp H.hh)))

theorem pass_iff (hg : Groups modes S b) (K : ℝ) :
    D.passes ⟨h,S⟩ K (D.input S b) ↔
    (∫ x, modes.state (tauReal L a) x^2 ∂dx L) ≤
      K^2 * (∫ t, modes.out t^2 ∂dx (tauReal L a)) := by
  unfold passes
  rw [← mul_le_mul_iff_right₀ (D.wp H.hh),H.state_energy hg,H.split_energy hg,
    show D.width h * (a 0*K^2*(‖D.input S b‖^2-power (D.timeKernel ⟨h,S⟩) (D.input S b))) =
      a 0 * (K^2 * (D.width h*(‖D.input S b‖^2-power (D.timeKernel ⟨h,S⟩) (D.input S b)))) by ring,
    mul_le_mul_iff_right₀ H.h₀]

theorem necessary (hK : 0 ≤ K) (hc : cost L a c h (tauReal L a) ≤ ENNReal.ofReal K)
    (b : Level L a c h → ℝ) : D.passes ⟨h,S⟩ K (D.input S b) := by
  obtain ⟨u,hg⟩ := groups_realized H.gap.some.H S b
  exact (H.pass_iff hg K).mpr ((cost_le_iff D.B.hL D.B.ha hK).mp hc u)

end Frame

theorem sufficient_cost (hK : 0 ≤ K) (hu : ∀ᶠ S : Finset (Level L a c h) in atTop,
    D.Frame S ∧ ∀ g ∈ tests, D.passes ⟨h,S⟩ K g) :
    cost L a c h (tauReal L a) ≤ ENNReal.ofReal K := by
  rw [cost_le_iff D.B.hL D.B.ha hK]
  intro u
  obtain ⟨S,⟨H,h⟩,b,hg⟩ := (hu.and (extend_groups D.B.hL u)).exists
  exact (H.pass_iff hg K).mp (h _ (H.input_mem b))

end Scaling

end BoundaryControl.Proof.Critical
