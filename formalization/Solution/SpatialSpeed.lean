module

public import Solution.SpatialModel

/-! A uniform strict gain between the spatial growth speed and the gauge on energies above half the minimum. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Rescale

open Spectrum Turning Short Edge Distribution HalfLine
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {v₁ v₂ q₁ q₂ u₁ u₂ : ℝ → ℝ}


def Gain (L : ℝ) (a : ℝ → ℝ) (d : ℝ) : Prop :=
  0 < d ∧ ∀ x ∈ Icc 0 L, ∀ E, m L a/2 ≤ E →
    V a x ≤ (p a x-d)*root a E x

variable (B : Band L a c 0)
include B


theorem gain_exists : ∃ d : ℝ, Gain L a d := by
  let e := m L a/2
  have he : 0 < e := half_pos (low B)
  have hp (x) (hx : x ∈ Icc 0 L) : 0 < root a e x :=
    root_pos B.ha.continuousOn (B.shifted he.le) hx
  have hc : ContinuousOn (fun x => p a x - V a x/root a e x) (Icc 0 L) :=
    (cont_p B.ha.continuousOn).sub ((cont_V B.ha.continuousOn).div
      (root_smooth B.ha (B.shifted he.le)).continuousOn (fun _ hx => (hp _ hx).ne'))
  have hj (x) (hx : x ∈ Icc 0 L) : 0 < p a x - V a x/root a e x := by
    have hl := p_pos ((drift_sign B.hL B.ha.continuousOn).mp (low B)) hx
    have hk : p a x < root a e x := by
      rw [← root_zero a x,root,root,add_zero]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ he)
    rw [sub_pos,div_lt_iff₀ (hp _ hx),V,sq]
    exact mul_lt_mul_of_pos_left hk hl
  obtain ⟨d,hd,hu⟩ := compact_min B.hL.le hc hj
  refine ⟨d,hd,fun x hx E hs => ?_⟩
  have h₁ := (div_lt_iff₀ (hp _ hx)).mp (lt_sub_comm.mp (hu x hx))
  have h₂ := pos_of_mul_pos_left ((sq_nonneg _).trans_lt h₁) (hp _ hx).le
  exact h₁.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl hs)) h₂.le)

theorem backward (hd : Gain L a d) (hh : 0 < h) (he : m L a/2 ≤ E) (hx : x ∈ Ioo 0 L) :
    ∃ r, HasDerivAt (fun t => V a (L-t)+E) r x ∧
    |r|/(V a (L-x)+E)+(|V a (L-x)+E+(Q L a c h (L-x)-E)|/root a E (L-x))/h ≤
      B.beta+2*(p a (L-x)-d)/h := by
  have ht := Ioo_subset_Icc_self (rev_in hx)
  have hp := ((half_pos (low B)).trans_le he).le
  have h₁ := ((D_at ((V_smooth B.ha).of_le (by simp)) (rev_in hx)).add_const E).comp x
    ((hasDerivAt_id' x).const_sub L)
  refine ⟨_,h₁,B.real_speed hh hp ht ?_ ?_⟩
  · simpa only [mul_neg_one,abs_neg] using! B.V_bound _ ht
  rw [show V a (L-x)+E+(Q L a c h (L-x)-E) =
    2*V a (L-x)+h*W L a c (L-x) by unfold Q; ring]
  exact (B.shift_bound hh ht (show 0 ≤ 2*V a (L-x) by unfold V; positivity)).trans
    (add_le_add ((mul_le_mul_of_nonneg_left (hd.2 _ ht _ he) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_assoc ..).symm) le_rfl)

end BoundaryControl.Proof.Endpoint.Rescale
