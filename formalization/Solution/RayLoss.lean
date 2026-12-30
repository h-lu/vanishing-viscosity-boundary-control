module

public import Solution.RayTrace

/-! Pointwise coercivity of the loss, with a separate bound at large imaginary part. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x d y u v w R : ℝ} {a c : ℝ → ℝ}

def curvature (u v w : ℝ) := (u⁻¹ - 2*v⁻¹ + w⁻¹)/6

theorem corr_eq (a : ℝ → ℝ) (y x : ℝ) : corr a y x =
    curvature (p a x) (root a y x) (root a (2*y) x) := by
  simp only [corr,rootInv,root_zero,curvature,mul_inv_rev]
  ring

namespace Curvature

variable (hu : 0 < u) (hy : 0 ≤ y) (hv : 0 < v) (hw : 0 < w)
  (hv' : v^2 = u^2+y) (hw' : w^2 = u^2+2*y)
include hu hy hv hw hv' hw'

theorem lower :
    y^2 / (12*u*(u^2+2*y)^2) ≤ curvature u v w := by
  have huv : u ≤ v := by nlinarith
  have hvw : v ≤ w := by nlinarith
  have huw := huv.trans hvw
  have eq : u⁻¹ - 2*v⁻¹ + w⁻¹ =
      y^2 / (u*v*w*(u+v)*(v+w)) * (2*(w+u+v)/(w+u)) := by
    have h₁ : u⁻¹-v⁻¹ = y/(u*v*(u+v)) := by field_simp; linarith
    have h₂ : v⁻¹-w⁻¹ = y/(v*w*(v+w)) := by field_simp; linarith
    have h₃ : w-u = 2*y/(w+u) := by field_simp; linarith
    calc
      _ = (u⁻¹-v⁻¹) - (v⁻¹-w⁻¹) := by ring
      _ = y * (w-u)*(w+u+v)/(u*v*w*(u+v)*(v+w)) := by
        rw [h₁,h₂]
        field_simp
        ring
      _ = _ := by rw [h₃]; ring
  have h₁ : u*v*w*(u+v)*(v+w) ≤ 4*u*(u^2+2*y)^2 := by
    calc
      _ ≤ u*w*w*(w+w)*(w+w) := by gcongr
      _ = _ := by rw [← hw']; ring
  have h₂ : 2 ≤ 2*(w+u+v)/(w+u) := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [curvature,eq]
  calc
    _ = (y^2 / (4*u*(u^2+2*y)^2) * 2) / 6 := by field_simp; ring
    _ ≤ _ := by gcongr

omit hy in
theorem large (ht : 4*u^2 ≤ y) :
    1/(15*u) ≤ curvature u v w := by
  have h₁ : 7/10 * v⁻¹ ≤ w⁻¹ := by
    have hl : 7*w ≤ 10*v := by nlinarith [sq_nonneg u]
    field_simp
    linarith
  have h₂ : v⁻¹ ≤ 6/13 * u⁻¹ := by
    have hl : 13*u ≤ 6*v := by nlinarith
    field_simp
    linarith
  rw [curvature,one_div,mul_inv_rev]
  linarith

end Curvature

theorem corr_bounds (hu : 0 < p a x) (hy : 0 ≤ y) :
    y^2/(12*p a x*(V a x+2*y)^2) ≤ corr a y x ∧
    (4*V a x ≤ y → 1/(15*p a x) ≤ corr a y x) := by
  rw [corr_eq,V]
  have hv : 0 < V a x+y := by unfold V; positivity
  have hw : 0 < V a x+2*y := by unfold V; positivity
  have hv' := Real.sqrt_pos_of_pos hv
  have hw' := Real.sqrt_pos_of_pos hw
  exact ⟨Curvature.lower hu hy hv' hw' (Real.sq_sqrt hv.le) (Real.sq_sqrt hw.le),
    Curvature.large hu hv' hw' (Real.sq_sqrt hv.le) (Real.sq_sqrt hw.le)⟩

theorem corr_nonneg (hu : 0 < p a x) (hy : 0 ≤ y) : 0 ≤ corr a y x :=
  le_trans (by unfold V; positivity) (corr_bounds hu hy).1

theorem correction_nonneg (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hm : 0 < m L a) (hy : 0 ≤ y) : 0 ≤ correction L a y := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_Icc L] with x hx
  exact corr_nonneg (p_pos ((drift_sign hL ha).mp hm) hx) hy

theorem correction_lower (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hm : 0 < m L a) (hy : 0 ≤ y) (hR : ∀ x ∈ Icc 0 L, p a x ≤ R) :
    L*(y^2/(12*R*(R^2+2*y)^2)) ≤ correction L a y := by
  rw [← int_const_dx hL.le,correction]
  apply integral_mono_ae (integrable_const _) (integrable_dx (corr_cont ha hm hy))
  filter_upwards [ae_Icc L] with x hx
  have hp := p_pos ((drift_sign hL ha).mp hm) hx
  apply le_trans _ (corr_bounds hp hy).1
  have := hR x hx
  have := hp.trans_le this
  unfold V
  gcongr


private theorem small_y (hu : 0 < u) (hd : 0 < d) (hb : d ≤ u^2) (hy : 0 ≤ y)
    (hl : y ≤ 4*u^2) :
    Real.sqrt (4*u^4+y^2) / Real.sqrt (u^2+(d+y)) ≤ 2*u-d/(6*u) := by
  have he : 0 < u^2+(d+y) := by positivity
  have ht : 0 ≤ 2*u-d/(6*u) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  rw [div_le_iff₀ (Real.sqrt_pos_of_pos he),Real.sqrt_le_iff,
    mul_pow,Real.sq_sqrt he.le]
  refine ⟨by positivity, ?_⟩
  have h₁ : 4*u^2-2*d/3 ≤ (2*u-d/(6*u))^2 := by
    have := sq_nonneg (d/(6*u))
    linarith [show (2*u-d/(6*u))^2 = 4*u^2-2*d/3+(d/(6*u))^2 by field_simp; ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ he.le)
  nlinarith [mul_le_mul_of_nonneg_right hl hy,
    mul_le_mul_of_nonneg_left (show u^2+(d+y) ≤ 6*u^2 by linarith) hd.le]

private theorem all_y (hu : 0 < u) (hd : 0 < d) (hy : 0 ≤ y) :
    Real.sqrt (4*u^4+y^2) / Real.sqrt (u^2+(d+y)) ≤ 2*u+y/(8*u) := by
  have he : 0 < u^2+(d+y) := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos_of_pos he),Real.sqrt_le_iff,mul_pow,Real.sq_sqrt he.le]
  let t := y/(8*u)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 8*u*t = y := by unfold t; field_simp
  have h₁ : y ≤ (2*u+t)^2 := by nlinarith [sq_nonneg (2*u-t)]
  have h₂ : (2*u)^2 ≤ (2*u+t)^2 := by gcongr; linarith
  refine ⟨by positivity, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (show u^2+y ≤ u^2+(d+y) by linarith)
    (sq_nonneg (2*u+t)))
  linarith only [mul_le_mul_of_nonneg_right h₁ hy,mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]

theorem propagation_loss (hp : 0 < p a x) (hd : 0 < d) (hb : d ≤ V a x)
    (hy : 0 ≤ y) (hr : p a x ≤ R) :
    Real.sqrt (4*(p a x)^4+y^2) / root a (d+y) x ≤
      2*p a x - d/(60*R) + 31/16*y*corr a y x := by
  have hR := hp.trans_le hr
  have h₁ : d/(60*R) ≤ d/(60*p a x) := by gcongr
  rcases le_total y (4*V a x) with h|h
  · apply (small_y hp hd hb hy h).trans
    have ht := corr_nonneg hp hy
    have h₂ : d/(60*p a x) ≤ d/(6*p a x) := by gcongr; norm_num
    linarith [mul_nonneg hy ht]
  · apply (all_y hp hd hy).trans
    have h₂ := mul_le_mul_of_nonneg_left ((corr_bounds hp hy).2 h) hy
    have h₃ : 4*d/(60*p a x) ≤ y/(60*p a x) := by
      gcongr
      linarith
    simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ h₃ ⊢
    linarith

end BoundaryControl.Proof.Spectrum
