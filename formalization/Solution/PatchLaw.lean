module

public import Solution.LocalWeights

/-! A contact law for nonnegative tests, detecting positive measure even for contact sets with empty interior. -/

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


def Law (L : ℝ) (a c f : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, Tendsto (fun p : Stage L a c => sampled f p.set) (stages L a c) (𝓝 r) ∧
    (0 < r ↔ 0 < volume (Function.support f ∩ Z L a))

theorem number_pos (J : Patch L a c) (hx : x ∈ Icc J.l J.r) :
    0 < number a J.y x := Real.sqrt_pos_of_pos (J.kp.trans (J.left hx))

namespace Localized

variable (H : Localized J f) (B : Band L a c 0)
include H B


theorem law (hf : ∀ x, 0 ≤ f x) : Law L a c f := by
  obtain ⟨F,hc,hp,ht⟩ := H.weighted_limit B
  refine ⟨_,ht,?_⟩
  let g x := number a J.y x * (f x*F x)
  have hz := Z_compact B.hL B.ha.continuousOn (by simpa using B.low)
  have hg : Continuous g := (number_cont a J.y).fun_mul (H.mul hc).cont
  have he (x) : 0 ≤ g x ∧ (g x ≠ 0 ↔ f x ≠ 0) := by
    by_cases hs : f x = 0
    · simp [g,hs]
    have hm := Ioo_subset_Icc_self (H.interior hs)
    have h : 0 < g x := mul_pos (number_pos J hm)
      (mul_pos (lt_of_le_of_ne (hf _) (Ne.symm hs)) (hp _ hm))
    exact ⟨h.le,iff_of_true h.ne' hs⟩
  have hi : IntegrableOn g (Z L a) := hg.continuousOn.integrableOn_compact hz
  have hn : 0 ≤ᵐ[volume.restrict (Z L a)] g := Eventually.of_forall fun x => (he x).1
  have hs : Function.support g = Function.support f := Set.ext fun x => (he x).2
  change 0 < (∫ x in Z L a, g x) / Real.pi ↔ _
  rw [div_pos_iff_of_pos_right Real.pi_pos,integral_pos_iff_support_of_nonneg_ae hn hi,
    Measure.restrict_apply' hz.measurableSet,hs]

end Localized

end BoundaryControl.Proof.Endpoint.Average
