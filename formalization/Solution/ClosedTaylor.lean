module

public import Solution.ContactLeft

/-! Mean value estimates for smooth coefficients, with one-sided derivatives at the endpoints. -/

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


theorem d_smooth (hL : 0 < L) (hu : ContDiffOn ℝ ∞ u (Icc 0 L)) :
    ContDiffOn ℝ ∞ (D L u) (Icc 0 L) :=
  ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hL)).mp hu).2

theorem d_at (hu : ContDiffOn ℝ ∞ u (Icc 0 L)) (hx : x ∈ Ioo 0 L) :
    HasDerivAt u (D L u x) x :=
  D_at (hu.of_le (by simp)) hx

theorem d_bound (hL : 0 < L) (hu : ContDiffOn ℝ ∞ u (Icc 0 L)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc 0 L, |D L (D L u) x| ≤ M := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (d_smooth hL (d_smooth hL hu)).continuousOn
  exact ⟨|K|+1,by positivity,fun x hx => (Real.norm_eq_abs _).symm.trans_le
    ((hK _ hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))⟩

theorem mvt (hu : ContDiffOn ℝ ∞ u (Icc 0 L)) (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) :
    ∃ t ∈ uIcc x y, u y-u x = D L u t * (y-x) := by
  have h (a b : ℝ) (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hh : a < b) :
      ∃ t ∈ Icc a b, u b-u a = D L u t * (b-a) := by
    obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope u (D L u) hh
      (hu.continuousOn.mono (Icc_subset_Icc ha.1 hb.2))
      (fun _ ht => d_at hu (Ioo_subset_Ioo ha.1 hb.2 ht))
    exact ⟨_,Ioo_subset_Icc_self ht,((eq_div_iff (sub_pos.mpr hh).ne').mp h).symm⟩
  rcases lt_trichotomy x y with he|he|he
  · rw [uIcc_of_le he.le]
    exact h _ _ hx hy he
  · exact ⟨x,left_mem_uIcc,by rw [he,sub_self,sub_self,mul_zero]⟩
  rw [uIcc_of_ge he.le]
  obtain ⟨t,ht,h⟩ := h _ _ hy hx he
  exact ⟨_,ht,by linarith⟩

theorem taylor (hL : 0 < L) (hu : ContDiffOn ℝ ∞ u (Icc 0 L))
    (hi : Icc s t ⊆ Icc 0 L) (hm : ∀ z ∈ Icc s t, |D L (D L u) z| ≤ M)
    (hx : x ∈ Icc s t) (hy : y ∈ Icc s t) :
    |u y-u x-D L u x*(y-x)| ≤ M*(y-x)^2 := by
  obtain ⟨z,hz,he⟩ := mvt hu (hi hx) (hi hy)
  have hz' := uIcc_subset_Icc hx hy hz
  obtain ⟨v,hv,h⟩ := mvt (d_smooth hL hu) (hi hx) (hi hz')
  have hv' := hm v (uIcc_subset_Icc hx hz' hv)
  have h₁ : |z-x| ≤ |y-x| := by
    rcases le_total x y with hxy|hxy
    · rw [uIcc_of_le hxy] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [hz.2]
    rw [uIcc_of_ge hxy] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [hz.1]
  rw [he,← sub_mul,h,abs_mul,abs_mul,← sq_abs (y-x),sq |y-x|,← mul_assoc M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hv' h₁ (abs_nonneg _) ((abs_nonneg _).trans hv'))
    (abs_nonneg _)

end BoundaryControl.Proof.Endpoint
