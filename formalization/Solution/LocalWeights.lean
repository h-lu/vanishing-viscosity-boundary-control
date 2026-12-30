module

public import Solution.TraceAverage

/-! Weak limit of the actual exponentially weighted right normal derivatives on a contact patch. -/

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


def sampled (f : ℝ → ℝ) (S : Finset (Level L a c h)) :=
  ∑ i ∈ S, Endpoint.weighted i * f i.energy

theorem charge_nonneg (i : Level L a c h) : 0 ≤ Endpoint.charge i := by
  unfold Endpoint.charge
  positivity

theorem weighted_nonneg (hh : 0 < h) (i : Level L a c h) : 0 ≤ Endpoint.weighted i :=
  mul_nonneg hh.le (charge_nonneg i)

theorem sampled_nonneg (hh : 0 < h) (hf : ∀ x, 0 ≤ f x) (S : Finset (Level L a c h)) :
    0 ≤ sampled f S := Finset.sum_nonneg fun i _ => mul_nonneg (weighted_nonneg hh i) (hf _)

namespace Localized

variable (H : Localized J f) (B : Band L a c 0)
include H B


theorem weighted_limit :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc J.l J.r) ∧ (∀ E ∈ Icc J.l J.r, 0 < F E) ∧
      Tendsto (fun p : Stage L a c => sampled f p.set) (stages L a c)
        (𝓝 ((∫ x in Z L a, number a J.y x * (f x*F x)) / Real.pi)) := by
  obtain ⟨F,hc,hp,ha⟩ := J.flux_approx B
  refine ⟨F,hc,hp,?_⟩
  obtain ⟨K,hK,hk⟩ := H.bound
  let R {h : ℝ} (i : Level L a c h) := f i.energy *
    (Endpoint.charge i - F i.energy*stress J.l J.r J.y i*damper J.deficit h i.energy)
  have ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h,
      (i.energy ≤ J.r → |R i| ≤ ε*K) ∧ (J.r < i.energy → R i = 0) := by
    intro ε he
    filter_upwards [ha ε he] with h hi i
    by_cases hz : f i.energy = 0
    · simp only [R,hz,zero_mul,abs_zero,implies_true,and_true]
      exact fun _ => by positivity
    have hm := Ioo_subset_Icc_self (H.interior hz)
    refine ⟨fun _ => ?_,fun h => (hm.2.not_gt h).elim⟩
    unfold R stress
    rw [ite_eq_left hm,abs_mul,mul_comm ε]
    exact mul_le_mul (hk _) (hi i hm) (abs_nonneg _) hK.le
  have hl := (sum_zero B J.r K hK R ht).add ((H.mul hc).trace_limit B)
  rw [zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun p => ?_)
  simp only [pairTrace,sampled]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold R Endpoint.weighted
  ring

end Localized

end BoundaryControl.Proof.Endpoint.Average
