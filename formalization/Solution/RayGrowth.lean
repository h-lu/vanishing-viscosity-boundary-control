module

public import Solution.RayEnergy

/-! Uniform bound for the entire interpolant of the original mode values. It retains both small-parameter losses. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x d y R : ℝ} {z : ℂ} {a c : ℝ → ℝ}


theorem F_positive (hp : Positive L a) (hx : x ∈ Icc 0 L) : F a x = P x a := by
  rw [F,P,integral_dx hx.1,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  exact fun t ht => by rw [p,abs_of_pos (hp t (Icc_subset_Icc le_rfl hx.2 ht))]

def attenuation (L : ℝ) (a : ℝ → ℝ) (d y R x : ℝ) :=
  P x a - x*d/(120*R) + 31/32*y*correction L a y

namespace Band

variable (B : Band L a c 0)


theorem tempo_integral (hh : 0 < h) (hy : 0 ≤ y) (hx : x ∈ Icc 0 L) :
    Dirichlet.prim (B.tempo h d y R) x ≤
      B.beta*L + 2*(attenuation L a d y R x/h) := by
  have hp := (integrable_dx (cont_p B.ha.continuousOn)).mono_measure (dx_mono hx.2)
  have hc := integrable_dx (corr_cont B.ha.continuousOn B.m_pos hy)
  have hc' := hc.mono_measure (dx_mono hx.2)
  have hle : (∫ t, corr a y t ∂dx x) ≤ correction L a y := by
    refine integral_mono_measure (dx_mono hx.2) ?_ hc
    filter_upwards [ae_Icc L] with t ht
    exact corr_nonneg (p_pos ((drift_sign B.hL B.ha.continuousOn).mp B.m_pos) ht) hy
  have hb : Integrable (fun t => 2 * p a t - d/(60*R) + 31/16*y*corr a y t) (dx x) :=
    ((hp.const_mul 2).sub' (integrable_const (d/(60*R)))).add
    (hc'.const_mul (31/16*y))
  rw [Dirichlet.prim_eq hx.1]
  unfold tempo
  rw [integral_add (integrable_const _) (hb.div_const h),int_const_dx hx.1,integral_div,
    integral_add ((hp.const_mul 2).sub' (integrable_const _)) (hc'.const_mul _),
    integral_sub (hp.const_mul 2) (integrable_const _),int_const_dx hx.1,
    integral_const_mul,integral_const_mul]
  apply add_le_add
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hx.2 B.beta_pos.le
  · rw [← mul_div_assoc 2 _ h]
    apply div_le_div_of_nonneg_right _ hh.le
    unfold attenuation P
    simp only [div_eq_mul_inv,mul_inv_rev]
    linarith only [mul_le_mul_of_nonneg_left hle hy]

theorem Y_estimate (hh : 0 < h) (r : Ray d y z) (hd : d ≤ m L a)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ R) (hx : x ∈ Icc 0 L) :
    ‖(B.medium hh).Y z x‖ ≤ B.pref * Real.exp (attenuation L a d y R x / h) := by
  rw [pref,div_mul_eq_mul_div,le_div_iff₀ B.κ_pos,mul_comm _ (κ _ _ _),← Real.exp_add]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _),← Real.exp_add]
  exact (B.energy_bound hh r hd hr hx).trans (Real.exp_le_exp.mpr
    ((B.tempo_integral (R := R) (d := d) hh r.hy hx).trans_eq (by ring)))

theorem Y_gauged (ha : Positive L a) (hh : 0 < h) (r : Ray d y z) (hd : d ≤ m L a)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ R) (hx : x ∈ Icc 0 L) :
    Real.exp (-F a x/h) * ‖(B.medium hh).Y z x‖ ≤
    B.pref * Real.exp ((-x*d/(120*R) + 31/32*y*correction L a y)/h) := by
  apply (mul_le_mul_of_nonneg_left (B.Y_estimate hh r hd hr hx) (Real.exp_pos _).le).trans_eq
  rw [F_positive ha hx,mul_left_comm,← Real.exp_add,attenuation]
  congr 2
  ring

theorem Y_simple (ha : Positive L a) (hh : 0 < h) (r : Ray d y z) (hd : d ≤ m L a)
    (hx : x ∈ Icc 0 L) :
    Real.exp (-F a x/h) * ‖(B.medium hh).Y z x‖ ≤
    B.pref * Real.exp (y * correction L a y/h) := by
  obtain ⟨R,hR,hr⟩ := exists_p_bound B.ha.continuousOn
  apply (B.Y_gauged ha hh r hd hr hx).trans
  have ht := mul_nonneg r.hy (correction_nonneg B.hL B.ha.continuousOn B.m_pos r.hy)
  apply mul_le_mul_of_nonneg_left _ B.pref_pos.le
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ hh.le
  have h₁ := hx.1
  have h₂ := r.hd
  rw [neg_mul,neg_div]
  linarith [show 0 ≤ x*d/(120*R) by positivity]

end Band

end BoundaryControl.Proof.Spectrum
