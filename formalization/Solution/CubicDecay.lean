module

public import Solution.CubicLimit

/-! Uniform compensation of the critical slope error by real resolvent curvature away from the vertex. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}


theorem ray_scale (hd : 0 < d) (hz : Ray 1 v z) : Ray d (d*v) (d*z) := by
  refine ⟨hd,mul_nonneg hd.le hz.hy,?_,?_⟩
  · rw [Complex.re_ofReal_mul,hz.re,mul_add,mul_one]
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos hd,hz.im]

theorem corr_scaled (B : Band L a c 0) (hR : 0 < R) (hr : ∀ x ∈ Icc 0 L, p a x ≤ R)
    (hd : 0 < d) (hs : 0 < s) (h : d*s ≤ 1) (hv : s ≤ v) :
    L/(12*R*(R^2+2)^2) * s^2 * d^2 ≤ correction L a (d*v) := by
  have h₁ := hs.trans_le hv
  have hl : d*s/(R^2+2) ≤ d*v/(R^2+2*(d*v)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hd.le)
      (sq_nonneg R),mul_le_mul_of_nonneg_right h (mul_pos hd h₁).le]
  apply le_trans _ (correction_lower B.hL B.ha.continuousOn B.m_pos (by positivity) hr)
  calc
    _ = L/(12*R) * (d*s/(R^2+2))^2 := by field_simp
    _ ≤ L/(12*R) * (d*v/(R^2+2*(d*v)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _)
        (div_nonneg B.hL.le (by positivity))
    _ = _ := by field_simp

namespace Scaling
variable (D : Scaling L a c)


def slopeFactor (d : ℝ) :=
  4/(Band.gap L a 0)^2*trace L a 0 +
    D.A*d*(tilt (Band.gap L a 0) d*D.B.C*trace L a 0 + 2/3*(D.B.A+D.B.C*trace L a 0))

theorem slope_eq (hh : D.A*d^3 = h) :
    D.B.slope h d - tauReal L a = D.slopeFactor d*d^2 := by
  rw [Band.slope,← trace_zero,slopeFactor,tilt,← hh]
  ring

theorem slope_bounded : ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    D.B.slope h (D.vertex h) - tauReal L a ≤ K*D.vertex h^2 := by
  have hc : Continuous D.slopeFactor := by unfold slopeFactor tilt; fun_prop
  obtain ⟨K,hK⟩ := exists_gt (max 0 (D.slopeFactor 0))
  rw [max_lt_iff] at hK
  refine ⟨K,hK.1,?_⟩
  filter_upwards [(hc.tendsto 0 |>.comp D.vz).eventually_le_const hK.2,self_mem_nhdsWithin]
    with h hb (hh : 0 < h)
  rw [D.slope_eq (D.vh hh)]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem strong_corr (hK : 0 < K) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v ≥ s,
      32*(K+D.A)*D.vertex h^2 ≤ correction L a (D.vertex h*v) := by
  obtain ⟨R,hR,hr⟩ := exists_p_bound D.B.ha.continuousOn
  let q := L/(12*R*(R^2+2)^2)
  have hp : 0 < q := div_pos D.B.hL (by positivity)
  have hA := D.pos
  let s := Real.sqrt (32*(K+D.A)/q)
  have hs : 0 < s := by unfold s; positivity
  have he : q*s^2 = 32*(K+D.A) := by
    rw [show s = _ from rfl,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  refine ⟨s,hs,?_⟩
  filter_upwards [(D.vz.mul_const s).eventually_le_const (by simp : (0:ℝ)*s < 1),
    self_mem_nhdsWithin] with h hu (hh : 0 < h) v hv
  rw [← he]
  exact corr_scaled D.B hR hr (D.vp hh) hs hu hv

end Scaling

end BoundaryControl.Proof.Critical
