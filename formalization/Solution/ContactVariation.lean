module

public import Solution.ModalCrossing

/-! One-sided variation of the last barrier at an energy attaining the optimal ratio. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}


def phase (a : ℝ → ℝ) (E x : ℝ) :=
  Real.sqrt (V a x+E) - 2*Real.sqrt (V a x-E)

def travel (a : ℝ → ℝ) (E x : ℝ) :=
  1/(2*Real.sqrt (V a x+E)) + 1/Real.sqrt (V a x-E)

theorem travel_nonneg (a : ℝ → ℝ) (E x : ℝ) : 0 ≤ travel a E x := by
  unfold travel
  positivity

theorem phase_cont (ha : ContinuousOn a (Icc 0 L)) (E : ℝ) :
    ContinuousOn (phase a E) (Icc 0 L) :=
  ((cont_V ha).add continuousOn_const).sqrt.sub
    (continuousOn_const.mul ((cont_V ha).sub continuousOn_const).sqrt)

theorem phase_mono (a : ℝ → ℝ) (x : ℝ) (ht : E ≤ t) : phase a E x ≤ phase a t x :=
  sub_le_sub (Real.sqrt_le_sqrt (add_le_add le_rfl ht))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left ht _)) (by norm_num))

theorem travel_deriv (he : 0 < E) (hx : E < V a x) :
    HasDerivAt (fun t => phase a t x) (travel a E x) E := by
  have h₁ := (((hasDerivAt_id' E).const_add (V a x)).sqrt (add_pos (he.trans hx) he).ne')
  have h₂ := (((hasDerivAt_id' E).const_sub (V a x)).sqrt (sub_pos.mpr hx).ne')
  convert h₁.sub (h₂.const_mul 2) using 1 <;> try rfl
  unfold travel
  ring

theorem variation_estimate (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (he : E ∈ Z L a) (hb : b = lastAllowed L a E) (ht : E ≤ t) (ht' : t ≤ V a L) :
    (∫ x in Ioo b L, (phase a t x - phase a E x)) ≤ starTime L a * (t-E) := by
  have hs := allowed_greatest hL ha he.1.1
  rw [← hb] at hs
  have hg := pairAction_le hL ha (z := (b,t)) ⟨⟨hs.1.1,he.1.1.trans ht,ht'⟩,hs.1.2.trans ht⟩
  have h := hg.trans (G_le_star hL ha hm ⟨he.1.1.trans ht,ht'⟩)
  have h₀ := he.2
  rw [← pairAction_last,← hb] at h₀
  let f (z x : ℝ) := Real.sqrt (V a x+z)
  let g (z x : ℝ) := Real.sqrt (V a x-z)
  have hf (z : ℝ) : Integrable (f z) (dx L) :=
    integrable_dx ((cont_V ha).add continuousOn_const).sqrt
  have hs' : volume.restrict (Ioo b L) ≤ dx L :=
    Measure.restrict_mono (Ioo_subset_Ioo_left hs.1.1.1) le_rfl
  have hg' (z : ℝ) : Integrable (g z) (volume.restrict (Ioo b L)) :=
    (integrable_dx ((cont_V ha).sub continuousOn_const).sqrt).mono_measure hs'
  have h₁ := integral_mono_measure hs' (f := fun x => f t x-f E x)
    (Eventually.of_forall fun _ => sub_nonneg.mpr (Real.sqrt_le_sqrt (add_le_add le_rfl ht)))
    ((hf t).sub (hf E))
  have h₂ (z : ℝ) : pairAction L a (b,z) =
      P L a + (∫ x, f z x ∂dx L) - 2*(∫ x in Ioo b L, g z x) := by
    rw [pairAction,intervalIntegral.integral_of_le hs.1.1.2,integral_Ioc_eq_integral_Ioo]
    rfl
  rw [h₂] at h h₀
  rw [integral_sub (hf t) (hf E)] at h₁
  rw [integral_sub ((hf t).mono_measure hs') ((hf E).mono_measure hs')] at h₁
  have h₃ (z : ℝ) : Integrable (phase a z) (volume.restrict (Ioo b L)) :=
    (integrable_dx (phase_cont ha z)).mono_measure hs'
  have h₄ (z : ℝ) : (∫ x in Ioo b L, phase a z x) =
      (∫ x in Ioo b L, f z x) - 2*(∫ x in Ioo b L, g z x) := by
    rw [← integral_const_mul,← integral_sub ((hf z).mono_measure hs') ((hg' z).const_mul _)]
    rfl
  rw [integral_sub (h₃ t) (h₃ E),h₄,h₄]
  linarith only [h,h₀,h₁]

end BoundaryControl.Proof.Endpoint
