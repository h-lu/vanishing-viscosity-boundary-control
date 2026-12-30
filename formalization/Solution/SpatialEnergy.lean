module

public import Solution.Fundamental

/-! Weighted energy along the spatial equation. Mixing terms are combined before applying Cauchy–Schwarz. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E : ℝ} {z : ℂ} {a c q u : ℝ → ℝ} {f g : ℝ → ℂ}


theorem integral_gronwall {e b : ℝ → ℝ} (hL : 0 < L)
    (hc : ContinuousOn e (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, ∃ r, HasDerivAt e r x ∧ r ≤ b x * e x)
    (hx : x ∈ Icc 0 L) :
    e x ≤ e 0 * Real.exp (Dirichlet.prim b x) := by
  let w := fun t => e t * Real.exp (-Dirichlet.prim b t)
  have hw : ContinuousOn w (Icc 0 L) :=
    hc.mul (Real.continuous_exp.comp_continuousOn (Dirichlet.prim_cont hL (integrable_dx hb)).neg)
  have h₁ (t : ℝ) (ht : t ∈ interior (Icc 0 L)) :
      ∃ r, HasDerivAt w r t ∧ r ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨r,hr,h⟩ := hd t ht
    have ht' := (Dirichlet.prim_deriv hL hb (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    refine ⟨_,hr.mul ht'.neg.exp,?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (-Dirichlet.prim b t)).le]
  have hm : AntitoneOn w (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hw
      (fun t ht => (h₁ t ht).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨r,hr,h⟩ := h₁ t ht
    rwa [hr.deriv]
  have h := hm (left_mem_Icc.mpr hL.le) hx hx.1
  unfold w at h
  rw [Dirichlet.prim_zero,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h
  exact h

def spatialEnergy (k : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :=
  k x * ‖f x‖^2 + ‖g x‖^2

namespace System

variable {k b : ℝ → ℝ} (s : System L h q z f g)

private theorem algebra (k k' q : ℝ) (u v z : ℂ) :
    k' * ‖u‖^2 + k * (2 * inner ℝ u ((h:ℂ)⁻¹*v)) +
      2 * inner ℝ v ((h:ℂ)⁻¹ * (q-z) * u) =
    k' * ‖u‖^2 + 2/h * inner ℝ (((k:ℂ) + (q-z))*u) v := by
  rw [mul_assoc (h:ℂ)⁻¹,← Complex.ofReal_inv,← Complex.real_smul,← Complex.real_smul,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm _ v,add_mul,inner_add_left,
    ← Complex.real_smul,real_inner_smul_left]
  ring

private theorem control (u v w : ℂ) {k k' : ℝ} (hh : 0 < h) (hk : 0 < k) :
    k' * ‖u‖^2 + 2/h * inner ℝ (w*u) v ≤
    (|k'|/k + (‖w‖ / Real.sqrt k)/h) * (k * ‖u‖^2 + ‖v‖^2) := by
  have hp := Real.sqrt_pos_of_pos hk
  have h₁ : inner ℝ (w*u) v ≤ ‖w‖ * ‖u‖ * ‖v‖ := by
    rw [← norm_mul]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _))
  have h₂ : 2 * Real.sqrt k * ‖u‖ * ‖v‖ ≤ k*‖u‖^2 + ‖v‖^2 := by
    have hm := sq_nonneg (Real.sqrt k * ‖u‖-‖v‖)
    rw [sub_sq,mul_pow,Real.sq_sqrt hk.le] at hm
    linarith
  rw [add_mul _ (_/h)]
  apply add_le_add
  · calc
      _ ≤ |k'| * ‖u‖^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ = |k'| / k * (k*‖u‖^2) := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  · calc
      _ ≤ 2/h * (‖w‖ * ‖u‖ * ‖v‖) := by gcongr
      _ = ‖w‖ / Real.sqrt k / h * (2 * Real.sqrt k * ‖u‖ * ‖v‖) := by field_simp
      _ ≤ _ := by gcongr

include s in
theorem energy (hL : 0 < L) (hh : 0 < h) (hk : ContinuousOn k (Icc 0 L))
    (hp : ∀ x ∈ Ioo 0 L, 0 < k x) (hb : ContinuousOn b (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, ∃ r, HasDerivAt k r x ∧
      |r| / k x + (‖(k x:ℂ) + (q x-z)‖ / Real.sqrt (k x))/h ≤ b x)
    (hx : x ∈ Icc 0 L) :
    spatialEnergy k f g x ≤ spatialEnergy k f g 0 * Real.exp (Dirichlet.prim b x) := by
  have hc : ContinuousOn (spatialEnergy k f g) (Icc 0 L) :=
    (hk.mul (s.fc.norm.pow 2)).add (s.gc.norm.pow 2)
  refine integral_gronwall hL hc hb ?_ hx
  intro y hy
  obtain ⟨r,hr,hle⟩ := hd y hy
  refine ⟨_,(hr.mul (s.df _ hy).norm_sq).add (s.dg _ hy).norm_sq,?_⟩
  rw [algebra]
  apply (control _ _ _ hh (hp _ hy)).trans
  have := hp y hy
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end System

end BoundaryControl.Proof.Spectrum
