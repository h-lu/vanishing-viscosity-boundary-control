module

public import Solution.PairGap

/-! A strictly negative shifted phase with a linear energy penalty on the entire complement of a contact neighborhood. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Distribution

open Spectrum Turning Short Wave Average Edge
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {U W₀ : Set ℝ}


variable (B : Band L a c 0)
include B


theorem past_gap (he : V a L ≤ E) :
    G L a E - starTime L a*E ≤ G L a (V a L)-starTime L a*V a L -
      (starTime L a-tauReal L a)*(E-V a L) := by
  simp only [G,BoundaryControl.d,full_allowed B.hL B.ha.continuousOn he,
    full_allowed B.hL B.ha.continuousOn (le_refl _),intervalIntegral.integral_same]
  linarith only [A_slope B.hL B.ha.continuousOn (low B) (v_pos B).le he]

theorem shift_gap (ho : IsOpen U) (hu : Z L a ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E, m L a ≤ E+2*δ → E ∉ U →
      adjusted L a E-2*BoundaryControl.d L a (E+2*δ) ≤ -δ-δ*E := by
  let σ := (starTime L a-tauReal L a)/2
  have hs : 0 < σ := half_pos (slope_pos B)
  obtain ⟨δ,hδ,hp⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 σ from Ioc_mem_nhdsGT hs).and
    (pair_gap B ho hu (1+2*starTime L a+V a L) hs)).exists
  refine ⟨δ,hδ.1,fun E he he' => ?_⟩
  have hl (x : ℝ) (hx : x ∈ Icc (m L a) (V a L)) (t : ℝ) (ht : 0 ≤ t)
      (ht' : x+t = E+2*δ) :
      G L a x-starTime L a*x - (starTime L a-tauReal L a)*t ≤
        -δ-δ*E-2*δ*starTime L a := by
    have h := hp _ (allowed_last B.hL B.ha.continuousOn hx) t ht (by simpa [ht'] using he')
    rw [pairAction_last] at h
    have hu' := mul_le_mul_of_nonneg_right hδ.2 ht
    have hv := mul_le_mul_of_nonneg_left hx.2 hδ.1.le
    unfold σ at *
    linarith only [h,hu',hv,congrArg (fun v => δ*v) ht',sq_nonneg δ]
  have hj : G L a (E+2*δ)-starTime L a*(E+2*δ) ≤ -δ-δ*E-2*δ*starTime L a := by
    rcases le_total (E+2*δ) (V a L) with h | h
    · simpa using hl _ ⟨he,h⟩ 0 le_rfl (add_zero _)
    exact (past_gap B h).trans (hl _ ⟨m_le B.ha.continuousOn (right_mem_Icc.mpr B.hL.le),
      le_rfl⟩ _ (sub_nonneg.mpr h) (add_sub_cancel _ _))
  unfold adjusted
  unfold G at hj
  linarith only [hj,A_mono L B.ha.continuousOn (show E ≤ E+2*δ by linarith [hδ.1])]

end BoundaryControl.Proof.Endpoint.Distribution
