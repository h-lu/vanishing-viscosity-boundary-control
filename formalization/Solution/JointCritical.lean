module

public import Solution.PowerError

/-! Convergence of both quadratic forms at the critical time, uniform in all real half-line inputs. -/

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


namespace Scaling
variable (D : Scaling L a c)


theorem joint (hp : Positive L a) :
    ∃ C r : ℝ, Approaches D.regime D.timeKernel model C r ∧
      Approaches D.regime D.spaceKernel model C r := by
  obtain ⟨C,r,hC,hr,_,hu⟩ := D.joint_domination hp
  have hm : Envelope model C r := by
    refine ⟨hC,hr,regular_model,fun {X v z} hX hz => ?_⟩
    exact le_of_tendsto (D.time_limit X z).norm (hu.mono fun _ h => h.1 hX hz)
  refine ⟨C,r,⟨hm,hu.mono (fun p h => ⟨hC,hr,D.time_regular p,h.1⟩),
    fun _ _ => D.time_limit _ _⟩,hm,?_,fun hX hz => D.space_limit hp hX hz.re_pos⟩
  filter_upwards [hu,D.gap] with p hd hg
  exact ⟨hC,hr,D.space_regular p hg.some.hh,hd.2⟩

theorem compare (hp : Positive L a) (hε : 0 < ε) :
    ∀ᶠ p in stages L a c, ∀ g : HalfLine.Space,
      |power (D.timeKernel p) g-power model g| ≤ ε*‖g‖^2 ∧
      |power (D.spaceKernel p) g-power model g| ≤ ε*‖g‖^2 := by
  obtain ⟨C,r,h₁,h₂⟩ := D.joint hp
  filter_upwards [(h₁.compare hε).filter_mono D.finer,
    (h₂.compare hε).filter_mono D.finer] with p hu hv g
  exact ⟨hu g,hv g⟩

end Scaling

end BoundaryControl.Proof.Critical
