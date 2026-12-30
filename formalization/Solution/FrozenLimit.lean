module

public import Solution.BoundaryLimits

/-! Convergence to a single decaying branch on every strictly positive scaled distance. -/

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

variable {q : ℝ} {k : ℂ}


namespace Scaling
variable (D : Scaling L a c)


theorem inv_vertex : Tendsto (fun h => (D.vertex h)⁻¹) (𝓝[>] (0:ℝ)) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨D.vz,Eventually.mono self_mem_nhdsWithin fun _ h => D.vp h⟩)

theorem minus_zero (hq : 0 < q) (hr : 0 < r) (hz : 0 < z.re) :
    Tendsto (fun h => phase (-waveNumber q (D.vertex h) z) q h (D.site r h))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' _
    (Real.tendsto_exp_atBot.comp (D.inv_vertex.const_mul_atTop_of_neg
      (show -q*r < 0 from mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) hr)))
  filter_upwards [D.wave_region hq hz,self_mem_nhdsWithin] with h hw (hh : 0 < h)
  rw [phase,Complex.norm_exp,Function.comp_apply,Real.exp_le_exp,Complex.div_ofReal_re,
    Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,
    Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show -(waveNumber q (D.vertex h) z).re - q ≤ -q by linarith [hw.1])
    (show 0 ≤ D.site r h from (mul_pos hr (D.wp hh)).le)) hh.le)
  rw [site,div_le_iff₀ hh]
  apply le_of_eq
  have := D.vp hh
  field_simp
  linear_combination -1 * D.wh hh

theorem frozen_limit (hq : 0 < q) (he : V a 0 = q^2) (hX : 0 < X) (hz : 0 < z.re) :
    Tendsto (fun h => (freeze q h (D.site (2*q*X) h):ℂ) *
      fixedY L a c h (D.vertex h*z) (D.site (2*q*X) h)) (𝓝[>] (0:ℝ))
        (𝓝 (damp X z/(2*q))) := by
  let r := 2*q*X
  let k := fun h => waveNumber q (D.vertex h) z
  let f := fun h => (freeze q h (D.site r h):ℂ) *
      fixedY L a c h (D.vertex h*z) (D.site r h)
  let g := fun h => phase (-k h) q h (D.site r h)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C,_,hc⟩ := interval_error D.B.hL (V_smooth D.B.ha)
  have ht := D.perturb_zero q r C D.B.N z
  have he' : Tendsto (fun h => f h*(2*k h) - (damp X z - g h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hu := (ht.const_mul 2).mul_const (4/q)
    rw [mul_zero,zero_mul] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [D.site_mem hr.le,D.wave_region hq hz,self_mem_nhdsWithin,
      ht.eventually_le_const (by positivity : 0 < q/4)] with h hx hw (hh : 0 < h) hs
    have H := D.B.medium hh
    have hf := frozen_bound H hq hw.1 hw.2 hx
      (fun t ht => perturb_bound D.B hq he hc hh (D.vp hh) hx ht z) hs
    rw [D.plus_exact hq hh] at hf
    unfold f fixedY
    rw [dite_eq_left H]
    exact hf
  have ht' := he'.add ((tendsto_const_nhds (x := damp X z)).sub (D.minus_zero hq hr hz))
  simp only [sub_zero,zero_add] at ht'
  have hk := (D.wave_limit q z).const_mul (2:ℂ)
  have hq' : (2:ℂ)*q ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hq.ne')
  apply (ht'.div hk hq').congr'
  filter_upwards [hk.eventually_ne hq'] with h hu
  change (f h*(2*k h) - (damp X z-g h) + (damp X z-g h))/(2*k h) = f h
  rw [sub_add_cancel,mul_div_cancel_right₀ _ hu]

end Scaling

end BoundaryControl.Proof.Critical
