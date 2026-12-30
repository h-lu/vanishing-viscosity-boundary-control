module

public import Solution.CubicDecay

/-! An integrable envelope for the whole pair of rays, with enough margin for spatial growth. -/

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


theorem decay_algebra (B : Band L a c 0) (hA : 0 < A) (hd : 0 < d)
    (hh : A*d^3 = h) (hK : 0 < K) (hs : 0 < s) (hv : 0 ≤ v)
    (hl : B.slope h d - tauReal L a ≤ K*d^2)
    (hc : ∀ u ≥ s, 32*(K+A)*d^2 ≤ correction L a (d*u)) :
    (d+d*v)*(B.slope h d - tauReal L a) - d*v/32 * correction L a (d*v)
      ≤ h*((K+(K+A)*s)/A-v) := by
  have he : h*((K+(K+A)*s)/A-v) = d^3*(K+(K+A)*s-A*v) := by
    rw [← hh]
    field_simp
  rw [he]
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ d+d*v by positivity)
  rcases le_total v s with hu|hu
  · have hn := correction_nonneg B.hL B.ha.continuousOn B.m_pos (mul_nonneg hd.le hv)
    linarith only [ht,mul_nonneg (mul_pos hd (show 0 < (1:ℝ)/32 by norm_num)).le
      (mul_nonneg hv hn),mul_le_mul_of_nonneg_left hu
        (show 0 ≤ d^3*(K+A) by positivity)]
  linarith only [ht,mul_le_mul_of_nonneg_left (hc v hu) (mul_nonneg hd.le hv),
    show 0 ≤ d^3*(K+A)*s by positivity]

def surcharge (L : ℝ) (a : ℝ → ℝ) (h d v : ℝ) :=
  Real.exp (31/32*(d*v)*correction L a (d*v)/h)

theorem surcharge_ge (B : Band L a c 0) (hh : 0 < h) (hd : 0 < d) (hv : 0 ≤ v) :
    1 ≤ surcharge L a h d v := by
  have hc := correction_nonneg B.hL B.ha.continuousOn B.m_pos (mul_nonneg hd.le hv)
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem charged_bound (G : Gapped L a c h) (hd : 0 < d) (hd' : d ≤ Band.gap L a 0/2)
    (hz : Ray 1 v z)
    (hg : h * gainSum S (d*z) ≤ (d+d*v)*G.B.slope h d - d*v * correction L a (d*v))
    (he : (d+d*v)*(G.B.slope h d - tauReal L a) - d*v/32 * correction L a (d*v)
      ≤ h*(M-v)) :
    ‖pivotTerm S d z‖ * surcharge L a h d v ≤ Real.exp (M-v) := by
  have hr := ray_scale hd hz
  have hs : d < Band.gap L a 0 := by linarith [G.B.gap_pos]
  rw [pivotTerm,norm_mul,damp_norm,inverse_norm G.positive hr.re_pos
    (fun i _ => hr.ne (hs.trans_le (G.energy i))),hr.re,surcharge,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ G.hh
  change h * (-_ * _ + gainSum S (d*z) + _) ≤ _
  have hh := G.hh
  field_simp
  linarith only [hg,he]

namespace Scaling
variable (D : Scaling L a c)


theorem charged : ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h),
    ∀ {v z}, Ray 1 v z → ‖pivotTerm S (D.vertex h) z‖ * surcharge L a h (D.vertex h) v ≤
      Real.exp (M-v) := by
  obtain ⟨K,hK,hu⟩ := D.slope_bounded
  obtain ⟨s,hs,hl⟩ := D.strong_corr hK
  refine ⟨(K+(K+D.A)*s)/D.A,?_⟩
  filter_upwards [D.B.gain_estimates,D.vz.eventually_le_const (half_pos D.B.gap_pos),
    D.B.eventually_gap,self_mem_nhdsWithin,hu,hl] with h hg hd hb (hh : 0 < h) hu hl S v z hz
  exact charged_bound ⟨D.B,hh,hb⟩ (D.vp hh) hd hz (hg S (ray_scale (D.vp hh) hz) hd)
    (decay_algebra D.B D.pos (D.vp hh) (D.vh hh) hK hs hz.hy hu hl)

end Scaling

end BoundaryControl.Proof.Critical
