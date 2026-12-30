module

public import Solution.SmoothedPair

/-! The smoothed pairing and the raw damped trace pairing differ by a vanishing error. -/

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

namespace Localized

variable (H : Localized J f) (B : Band L a c 0)
include H B


theorem pair_error (hf : ∀ x, f x ≠ 0 → x ∈ Icc s t) :
    Tendsto (fun p : Stage L a c =>
      (∫ x in Icc s t, smoothed J p.set x * (f x*damper J.deficit p.h x)) -
      Real.pi * pairTrace J (fun x => f x*damper J.deficit p.h x) p.set)
      (stages L a c) (𝓝 0) := by
  let g h x := f x*damper J.deficit h x
  let F {h : ℝ} (i : Level L a c h) := stress J.l J.r J.y i *
    (average (width h) i.energy (g h) - Real.pi * g h i.energy)
  obtain ⟨M,hM,hm⟩ := J.stress_bound B
  have hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h,
      (i.energy ≤ J.r → |F i| ≤ ε*M) ∧ (J.r < i.energy → F i = 0) := by
    intro ε hε
    filter_upwards [hm,H.average_uniform B hε] with h hb ha i
    by_cases hi : i.energy ∈ Icc J.l J.r
    · refine ⟨fun _ => ?_,fun h => (hi.2.not_gt h).elim⟩
      unfold F stress
      rw [ite_eq_left hi,abs_mul,mul_comm ε]
      exact mul_le_mul (hb _ hi) (ha _ hi) (abs_nonneg _) hM.le
    simp only [F,stress,hi,ite_false,zero_mul,abs_zero,implies_true,and_true]
    exact fun _ => by positivity
  refine (sum_zero B J.r M hM F hp).congr' ?_
  filter_upwards [stage_h.eventually self_mem_nhdsWithin] with p (hh : 0 < p.h)
  rw [average_sum J hh _ (H.damped B p.h).cont (fun x hx => hf x (left_ne_zero_of_mul hx)),
    pairTrace,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [F,g]
  ring

end Localized

end BoundaryControl.Proof.Endpoint.Average
