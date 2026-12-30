module

public import Solution.Window

/-! The normalized characteristic determinant is the product over actual Dirichlet levels. Finite disks suffice, even when levels nearly coincide. -/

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

def remainder (R : ℝ) := (strip G.H G.positive (G.window R)).choose

theorem remainder_entire (R : ℝ) : Differentiable ℂ (G.remainder R) :=
  (strip G.H G.positive (G.window R)).choose_spec.1

theorem factorization (R : ℝ) (z : ℂ) :
    G.H.det z = poly (G.window R) z * G.remainder R z :=
  (strip G.H G.positive (G.window R)).choose_spec.2 z

include G in
theorem det_ne (hz : z.re ≤ 0) : G.H.det z ≠ 0 := by
  intro hq
  obtain ⟨i,rfl⟩ := (G.H.det_zero_iff _).mp hq
  exact (G.positive i).not_ge hz

def outer (R : ℝ) := G.remainder R * guardProd (G.window R) R

theorem outer_entire (R : ℝ) : Differentiable ℂ (G.outer R) :=
  (G.remainder_entire R).mul (guard_entire _ _)

theorem outer_eq (R : ℝ) (z : ℂ) :
    G.H.det z * guardProd (G.window R) R z = poly (G.window R) z * G.outer R z := by
  rw [G.factorization R,outer,Pi.mul_apply,mul_assoc]

theorem outer_zero (R : ℝ) : G.outer R 0 = G.H.det 0 := by
  simpa [poly,guardProd,guardFactor,atom] using (G.outer_eq R 0).symm

theorem outer_ne (hz : ‖z‖ < R) : G.outer R z ≠ 0 := by
  apply mul_ne_zero
  · exact strip_ne G.H G.positive (fun _ => G.mem_window.mpr)
      (G.remainder_entire R) (G.factorization R) hz
  · exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      guard_ne (G.positive i) (G.mem_window.mp hi) hz

theorem outer_le (hz : ‖z‖ = R) : ‖G.outer R z‖ ≤ ‖G.H.det z‖ := by
  rw [G.factorization R,outer,Pi.mul_apply,norm_mul,norm_mul,mul_comm ‖G.remainder R z‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [guardProd,poly,norm_prod,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi =>
    guard_le (G.positive i) (G.mem_window.mp hi) hz

theorem outer_limit (z : ℂ) : Tendsto (fun R => G.outer R z) atTop (𝓝 (G.H.det 0)) := by
  apply disk_convergence (G.det_ne le_rfl) (fun R _ => G.outer_entire R)
    (fun _ _ _ hv => G.outer_ne (mem_ball_zero_iff.mp hv)) (fun _ _ => G.outer_zero _)
  intro ε hε
  obtain ⟨C,hC⟩ := G.H.growth hε
  refine ⟨C,fun R _ z hz => (G.outer_le hz).trans ?_⟩
  rw [← hz]
  exact hC z L (right_mem_Icc.mpr G.B.hL.le)

include G in
theorem hasProd (z : ℂ) :
    HasProd (fun i : Level L a c h => atom i.energy z) (G.H.det z / G.H.det 0) := by
  classical
  let P := ∏' i : Level L a c h, atom i.energy z
  have ht : Tendsto (fun S : Finset (Level L a c h) => poly S z) atTop (𝓝 P) :=
    (G.product_exists z).hasProd
  have he := ((ht.comp G.cofinal).mul (G.outer_limit z))
  have hg := (G.guard_limit z).const_mul (G.H.det z)
  rw [mul_one] at hg
  have hu : P * G.H.det 0 = G.H.det z :=
    tendsto_nhds_unique he (hg.congr (fun R => G.outer_eq R z))
  rw [← (eq_div_iff (G.det_ne le_rfl)).mpr hu]
  exact ht

include G in
theorem blaschke_limit (hz : 0 ≤ z.re) :
    Tendsto (fun S : Finset (Level L a c h) => HalfLine.blaschke S Level.energy z) atTop
      (𝓝 (G.H.det z / G.H.det (-z))) := by
  classical
  have h₀ := G.det_ne (z := 0) le_rfl
  have hn := G.det_ne (z := -z) (by simpa using hz)
  have h₁ : Tendsto (fun S : Finset (Level L a c h) => poly S z) atTop
      (𝓝 (G.H.det z / G.H.det 0)) := G.hasProd z
  have h₂ : Tendsto (fun S : Finset (Level L a c h) => poly S (-z)) atTop
      (𝓝 (G.H.det (-z) / G.H.det 0)) := G.hasProd (-z)
  have he := h₁.div h₂ (div_ne_zero hn h₀)
  rw [div_div_div_cancel_right₀ h₀] at he
  apply he.congr
  intro S
  change poly S z / poly S (-z) = _
  rw [poly,poly,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [atom_eq (G.positive i),atom_eq (G.positive i),sub_neg_eq_add,
    div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (G.positive i).ne')]
  rfl

end Gapped

end BoundaryControl.Proof.Spectrum
