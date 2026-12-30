module

public import Solution.EdgeWindow

/-! Scaled windows supply the regular crossing constants independently of the energy drop. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


namespace Window

variable (U : Window L y z E r k N (Q L a c h)) (B : Band L a c 0)
include U B


theorem cross (hh : 0 < h) (hb : b ∈ Ioo y z) (he : Q L a c h b = E)
    (hm : 1 ≤ M) (h₁ : N ≤ M*k) (h₂ : N^2 ≤ M*k) (h₃ : 2*N^2 ≤ M) :
    Regular M L y b h a c E := by
  have ht := Ioo_subset_Icc_self hb
  have hb' := Icc_subset_Icc_right U.last.le ht
  have hk := U.deriv b ht
  have hr := U.size
  have hp := U.large_pos
  have hn := mul_pos U.slope hr
  have hs := hn.trans_le hk
  have hm' := zero_lt_one.trans_le hm
  have hj := (le_abs_self _).trans (U.upper b hb')
  have hw : N*r ≤ M*D L (Q L a c h) b :=
    (mul_le_mul_of_nonneg_right h₁ hr.le).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk hm'.le)
  have ha (t) (hx : t ∈ Icc y z) :
      ∃ d, k*r ≤ d ∧ Q L a c h t-E = d*(t-b) := by
    obtain ⟨d,hd,he'⟩ := mvt (q_smooth B h) (U.yz_sub ht) (U.yz_sub hx)
    rw [he] at he'
    exact ⟨_,U.deriv d (uIcc_subset_Icc ht hx hd),he'⟩
  refine regular_of_bounds B hh hm U.left ⟨hb.1,hb.2.trans U.last⟩ he hs ?_
    (fun _ hx => (U.upper _ hx).trans hw) ?_ ?_
  · intro x hx
    calc
      _ ≤ N*(N*r) := mul_le_mul (U.second _ hx) U.length (sub_nonneg.mpr U.total.le) hp.le
      _ = N^2*r := by ring
      _ ≤ (M*k)*r := mul_le_mul_of_nonneg_right h₂ hr.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk hm'.le
  · intro x hx
    rcases le_total x z with hz|hz
    · obtain ⟨d,hd,he⟩ := ha x ⟨hx.1,hz⟩
      rw [he,abs_mul,abs_of_pos (hn.trans_le hd),← mul_assoc,mul_comm |x-b|]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      refine hj.trans ((mul_le_mul_of_nonneg_right h₁ hr.le).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd hm'.le
    have hu : |x-b| ≤ N*r := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hb.2.le.trans hz))]
      exact (sub_le_sub hx.2 hb.1.le).trans U.length
    refine (mul_le_mul hu hj hs.le (by positivity)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((U.rise x ⟨hz,hx.2⟩).trans (le_abs_self _)) hm'.le)
    linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg r)]
  intro x hx
  rcases le_total x z with hz|hz
  · obtain ⟨d,hd,he⟩ := ha x ⟨hx.1,hz⟩
    rw [he,mul_left_comm,← sq]
    exact mul_nonneg (hn.le.trans hd) (sq_nonneg _)
  exact mul_nonneg (sub_nonneg.mpr (hb.2.le.trans hz))
    ((show 0 ≤ r^2/2 by positivity).trans (U.rise x ⟨hz,hx.2⟩))

end Window

end BoundaryControl.Proof.Endpoint.Edge
