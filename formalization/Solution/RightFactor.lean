module

public import Solution.PointBound

/-! Separating the spatial factor from the interpolation denominators at each actual energy. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {σ K : ℝ} {z : ℂ}
open Contour


theorem mode_backward (G : Gapped L a c h) (i : Level L a c h) (hx : x ∈ Icc 0 L) :
    |i.φ x| ≤ G.B.pref * Real.exp ((P L a-P x a)/h) * |i.rightFlux| := by
  have he := (G.positive i).le
  have h₀ : -i.φ (L-0) = 0 := by rw [sub_zero,i.right,neg_zero]
  have ht := (i.flow G.H).rev.transfer G.B.hL G.hh h₀ G.B.κ_pos G.B.beta_pos.le
    ((rev_cont (cont_V G.B.ha.continuousOn)).add continuousOn_const)
    (fun _ ht => G.B.klower he _ (rev_mem ht)) (rev_cont (cont_p G.B.ha.continuousOn))
    (fun _ ht => G.B.backward_speed G.hh he ht) (rev_mem hx)
  rw [sub_sub_cancel,abs_neg,sub_zero,reflected_P G.B.ha.continuousOn hx] at ht
  exact ht

theorem residue_Y (G : Gapped L a c h) (hi : i ∈ G.window R) (hx : x ∈ Icc 0 L) :
    |residue (G.window R) i| * ‖G.H.Y i.energy x‖ ≤
      h * G.B.pref^2 * i.rightFlux^2 * Real.exp ((P L a+(P L a-P x a))/h) := by
  have hh := G.hh
  have hp := G.B.pref_pos
  have he : |i.φ x| = |i.flux| * ‖G.H.Y i.energy x‖ := by
    have hx' := congrArg norm (G.H.mode_eq i.mode hx).1
    rwa [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hx'
  have hy := G.det_upper (le_refl (0:ℝ))
  rw [zero_action,neg_zero] at hy
  apply (mul_le_mul_of_nonneg_right (residue_bound G hi) (norm_nonneg _)).trans
  rw [mul_right_comm _ |i.rightFlux|,mul_assoc _ |i.flux|,← he]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hy hh.le)
    (mode_backward G i hx) (abs_nonneg _) (by positivity)) (abs_nonneg _)).trans_eq
  rw [add_div,Real.exp_add,← sq_abs i.rightFlux]
  ring

def smoothFactor (v : ℝ) := 2*(1-Real.exp (-v))⁻¹^2

theorem smoothFactor_nonneg (v : ℝ) : 0 ≤ smoothFactor v := by unfold smoothFactor; positivity

theorem denom_estimate {y : ℂ} (hv : 0 < v) (he : v ≤ E)
    (hy : 1/2 ≤ ‖y‖) (hz : z.re = 0) :
    ‖y * smooth E^2‖⁻¹ * ‖(E:ℂ)-z‖⁻¹ ≤ smoothFactor v * E := by
  have hp := hv.trans_le he
  have hi : ‖y‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hu := smooth_inverse (z := ↑E) hv he
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hu
  have hj : E ≤ ‖(E:ℂ)-z‖ := by
    simpa [hz] using Complex.re_le_norm ((E:ℂ)-z)
  rw [norm_mul,norm_pow,mul_inv,← inv_pow]
  apply (mul_le_mul (mul_le_mul hi (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity) (by norm_num)) (inv_anti₀ hp hj) (by positivity) (by positivity)).trans_eq
  unfold smoothFactor
  field_simp

theorem damp_budget (J : Timing L a c T Ω) (hh : 0 < h)
    (hs : spanLimit L a c Ω < σ) (ht : σ < T) (he : 0 < E) (p : ℝ) :
    Real.exp (p/h) * ‖damp ((T-σ)/h) E‖ * ‖damp (σ*Ω/(2*h)) (node Ω E)‖ ≤
      Real.exp ((p-T*(E+radius Ω E)/2+loss L a c T Ω)/h) := by
  have hv := radius_increment (le_refl (0:ℝ)) J.hΩ.le E
  rw [radius_zero he.le] at hv
  rw [damp_norm,damp_norm,Complex.ofReal_re,Complex.ofReal_re,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp,node,loss]
  have hΩ := J.hΩ
  have hb := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.le)
  have hc := mul_le_mul_of_nonneg_right hs.le hΩ.le
  have hd := mul_pos (sub_pos.mpr ht) hΩ
  rw [show p/h + -E*((T-σ)/h) + -((E+radius Ω E)/Ω)*(σ*Ω/(2*h)) =
    (p-E*(T-σ)-(E+radius Ω E)*σ/2)/h by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith only [hb,hc,hd]) hh.le

end BoundaryControl.Proof.Short
