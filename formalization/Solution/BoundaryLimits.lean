module

public import Solution.BoundaryScale

/-! Limit algebra in the critical spatial layer, with the point at the boundary excluded only for the incoming exponential. -/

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


def fixedY (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) (z : ℂ) (x : ℝ) :=
  if H : Medium L a c h then H.Y z x else 0

namespace Scaling
variable (D : Scaling L a c)


def site (r h : ℝ) := r * D.width h

theorem site_zero (r : ℝ) : Tendsto (D.site r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using! D.wz.const_mul r

theorem site_mem (hr : 0 ≤ r) : ∀ᶠ h in 𝓝[>] (0:ℝ), D.site r h ∈ Icc 0 L := by
  filter_upwards [self_mem_nhdsWithin,(D.site_zero r).eventually_le_const D.B.hL]
    with h (hh : 0 < h) hs
  exact ⟨mul_nonneg hr (D.wp hh).le,hs⟩

theorem site_sq (r : ℝ) :
    Tendsto (fun h => D.site r h ^ 2/h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := D.vz.const_mul (r^2*D.A)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [site,width,eq_div_iff hh.ne']
  linear_combination -r^2*D.A*D.vertex h * D.vh hh

theorem perturb_zero (q r C M : ℝ) (z : ℂ) :
    Tendsto (fun h => perturb q (D.vertex h) h (D.site r h) C M z * D.site r h/h)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (((D.site_sq r).const_mul C).add ((D.site_zero r).const_mul M)).add
    (D.vz.const_mul ((‖z‖/(2*q))^2*r))
  simp only [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [perturb,eq_div_iff hh.ne',add_mul,add_mul _ _ h,mul_assoc C,div_mul_cancel₀ _ hh.ne',
    site,width]
  linear_combination (‖z‖/(2*q))^2*r*D.vertex h * (D.vh hh).symm

theorem wave_limit (q : ℝ) (z : ℂ) :
    Tendsto (fun h => waveNumber q (D.vertex h) z) (𝓝[>] (0:ℝ)) (𝓝 (q:ℂ)) := by
  simpa [waveNumber] using! tendsto_const_nhds (x := (q:ℂ)) |>.sub
    ((D.vz.ofReal.mul_const z).div_const (2*q))

theorem wave_region (hq : 0 < q) (hz : 0 < z.re) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), q/2 ≤ (waveNumber q (D.vertex h) z).re ∧
        (waveNumber q (D.vertex h) z).re ≤ q := by
  filter_upwards [((Complex.continuous_re.tendsto _).comp (D.wave_limit q z)).eventually_const_le (show q/2 < (q:ℂ).re from half_lt_self hq),
    self_mem_nhdsWithin] with h hu (hh : 0 < h)
  refine ⟨hu,?_⟩
  rw [waveNumber,Complex.sub_re,Complex.ofReal_re,
    show (2:ℂ)*q = ↑(2*q) by push_cast; rfl,Complex.div_ofReal_re,Complex.re_ofReal_mul]
  exact sub_le_self _ (div_nonneg (mul_pos (D.vp hh) hz).le (by positivity))

theorem plus_exact (hq : 0 < q) (hh : 0 < h) (X : ℝ) (z : ℂ) :
    phase (waveNumber q (D.vertex h) z) q h (D.site (2*q*X) h) = damp X z := by
  have hu : (D.width h:ℂ) * D.vertex h = h := by exact_mod_cast D.wh hh
  have hq' := Complex.ofReal_ne_zero.mpr hq.ne'
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [phase,site,waveNumber,damp]
  congr 1
  push_cast
  field_simp
  linear_combination -X*z*hu

end Scaling

end BoundaryControl.Proof.Critical
