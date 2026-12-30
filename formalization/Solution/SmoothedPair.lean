module

public import Solution.LocalError

/-! Integrating the smoothed finite trace against a continuous compact test. -/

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


def pairTrace (J : Patch L a c) (f : ℝ → ℝ) (S : Finset (Level L a c h)) :=
  ∑ i ∈ S, h*(stress J.l J.r J.y i*f i.energy)

theorem smoothed_cont (J : Patch L a c) (hh : 0 < h)
    (S : Finset (Level L a c h)) : Continuous (smoothed J S) := by
  unfold smoothed
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul (poisson_cont (width_pos hh) _)).mul continuous_const

theorem average_sum (J : Patch L a c) (hh : 0 < h) (S : Finset (Level L a c h))
    (hc : Continuous f) (hf : ∀ x, f x ≠ 0 → x ∈ Icc s t) :
    (∫ x in Icc s t, smoothed J S x * f x) =
      ∑ i ∈ S, h*(stress J.l J.r J.y i*average (width h) i.energy f) := by
  let m (i : Level L a c h) (x : ℝ) :=
    h*(stress J.l J.r J.y i*(poisson (width h) (i.energy-x)*f x))
  have hi i : Continuous (m i) :=
    continuous_const.mul (continuous_const.mul ((poisson_cont (width_pos hh) _).mul hc))
  have he x : smoothed J S x*f x = ∑ i ∈ S, m i x := by
    rw [smoothed,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold localTerm m
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn_Icc)]
  apply Finset.sum_congr rfl
  intro i _
  rw [average_cut (width_pos hh) _ hf]
  unfold m
  rw [integral_const_mul,integral_const_mul]

end BoundaryControl.Proof.Endpoint.Average
