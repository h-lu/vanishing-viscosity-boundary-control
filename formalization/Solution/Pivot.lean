module

public import Solution.Product

/-! The derivative at a simple zero identifies the limit of the finite reflection coefficient, with the original h scaling. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


open HalfLine
open scoped Classical

theorem remainder_limit (z : ℂ) : Tendsto (fun R => G.remainder R z) atTop (𝓝 (G.H.det 0)) := by
  have he := (G.outer_limit z).div (G.guard_limit z) one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop ‖z‖] with R hr
  have hp : guardProd (G.window R) R z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => guard_ne (G.positive i) (G.mem_window.mp hi) hr
  exact mul_div_cancel_right₀ _ hp

theorem det_deriv (hi : i ∈ G.window R) :
    deriv G.H.det i.energy =
      -(↑i.energy:ℂ)⁻¹ * poly ((G.window R).erase i) i.energy * G.remainder R i.energy := by
  let S := (G.window R).erase i
  have h₀ : G.H.det = fun z =>
      atom i.energy z * poly S z * G.remainder R z := by
    ext z : 1
    rw [G.factorization R,poly,poly,← Finset.mul_prod_erase _ _ hi]
  have h₁ : HasDerivAt (atom i.energy) (-(↑i.energy:ℂ)⁻¹) (↑i.energy) := by
    simpa only [one_div] using! (((hasDerivAt_id' (↑i.energy:ℂ)).div_const (↑i.energy:ℂ)).const_sub 1)
  have h₂ := ((h₁.mul (poly_entire S _).hasDerivAt).mul (G.remainder_entire R _).hasDerivAt).deriv
  rw [show atom i.energy * poly S * G.remainder R = G.H.det from h₀.symm,
    Pi.mul_apply,atom_eq (G.positive i),sub_self,zero_div,zero_mul,add_zero,zero_mul,zero_mul,
    add_zero] at h₂
  exact h₂

theorem erased_limit (i : Level L a c h) :
    Tendsto (fun R => poly ((G.window R).erase i) i.energy) atTop
      (𝓝 (-↑i.energy * deriv G.H.det i.energy / G.H.det 0)) := by
  have ht := tendsto_const_nhds (x := -↑i.energy * deriv G.H.det i.energy)
    (f := (atTop : Filter ℝ))
  apply (ht.div (G.remainder_limit i.energy) (G.det_ne le_rfl)).congr'
  filter_upwards [eventually_gt_atTop i.energy] with R hr
  have hne : G.remainder R i.energy ≠ 0 := strip_ne G.H G.positive
    (fun _ => G.mem_window.mpr) (G.remainder_entire R) (G.factorization R)
      (by simpa [Complex.norm_real,abs_of_pos (G.positive i)] using hr)
  have hp := Complex.ofReal_ne_zero.mpr (G.positive i).ne'
  change -↑i.energy * deriv G.H.det i.energy / G.remainder R i.energy = _
  rw [G.det_deriv (G.mem_window.mpr hr)]
  field_simp

include G in
theorem pivot_formula (hi : i ∈ S) :
    (pivot S Level.energy i:ℂ) =
      2 * poly (S.erase i) i.energy / poly S (-↑i.energy) := by
  have he : poly S (-↑i.energy) = 2 * poly (S.erase i) (-↑i.energy) := by
    rw [poly,poly,← Finset.mul_prod_erase S _ hi]
    have hn := Complex.ofReal_ne_zero.mpr (G.positive i).ne'
    simp [atom,hn,one_add_one_eq_two]
  rw [he,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0),pivot,← blaschke_real,
    poly,poly,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [atom_eq (G.positive j),atom_eq (G.positive j),sub_neg_eq_add,
    div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (G.positive j).ne')]
  rfl

theorem pivot_limit (i : Level L a c h) :
    Tendsto (fun R => (pivot (G.window R) Level.energy i:ℂ)) atTop
      (𝓝 (-(2:ℂ)*i.energy * deriv G.H.det i.energy / G.H.det (-↑i.energy))) := by
  have h₀ := G.det_ne (z := 0) le_rfl
  have hn := G.det_ne (z := -↑i.energy) (by simpa using (G.positive i).le)
  have ht : Tendsto (fun S : Finset (Level L a c h) => poly S (-↑i.energy)) atTop
      (𝓝 (G.H.det (-↑i.energy) / G.H.det 0)) := G.hasProd _
  have hl := ((G.erased_limit i).const_mul 2).div (ht.comp G.cofinal) (div_ne_zero hn h₀)
  rw [← mul_div_assoc,div_div_div_cancel_right₀ h₀,← mul_assoc,mul_neg,← neg_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop i.energy] with R hR using (G.pivot_formula (G.mem_window.mpr hR)).symm

end Gapped

end BoundaryControl.Proof.Spectrum
