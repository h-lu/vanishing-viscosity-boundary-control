module

public import Solution.PhaseEnvelope
import all Solution.RayLog

/-! The exact real-axis term in the ray estimate, with the same second-difference correction for the spatial propagation. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


theorem sharp_log (r : Ray d y z) (he : d < E) :
    gain E z ≤ logRatio E d + y*((E+d)⁻¹+(E-d)⁻¹) -
      y/3*(E⁻¹-2*(E+y)⁻¹+(E+2*y)⁻¹) := by
  have hd := r.hd
  have hy := r.hy
  have hp := hd.trans he
  have h₁ := log_plus (show 0 < E+d by positivity) hy
  have h₂ := log_minus (sub_pos.mpr he) (sub_le_self E hd.le) hy
  rw [← r.plus_sq,Real.log_pow,Nat.cast_ofNat] at h₁
  rw [← r.minus_sq,Real.log_pow,Nat.cast_ofNat] at h₂
  have ht : (4/3)*y^3/(E*(E+y)*(E+2*y)) =
      2 * (y/3*(E⁻¹-2*(E+y)⁻¹+(E+2*y)⁻¹)) := by
    field_simp
    ring
  rw [ht,div_eq_mul_inv (2*y)] at h₂
  rw [div_eq_mul_inv (2*y)] at h₁
  unfold gain logRatio
  linarith only [h₁,h₂]

theorem sharp_sum (S : Finset (Level L a c h)) (hh : 0 < h) (r : Ray d y z)
    (he : ∀ i ∈ S, d < i.energy) :
    h * gainSum S z ≤ logProduct S d + y*finiteSpeed S d -
      y/3*(weight S 0-2*weight S y+weight S (2*y)) := by
  simp only [gainSum,logProduct,finiteSpeed,weight,add_zero,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply (mul_le_mul_of_nonneg_left (sharp_log r (he _ hi)) hh.le).trans_eq
  simp only [div_eq_mul_inv,sub_eq_add_neg]
  ring

theorem sharp_estimates (B : Band L a c 0) (hd : d ∈ Ioo 0 (m L a)) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (S : Finset (Level L a c h)) {y : ℝ} {z : ℂ},
      Ray d y z → h * gainSum S z ≤ phase L a d + ε +
        y*(speed L a d + ε - correction L a y) := by
  classical
  obtain ⟨b⟩ := exists_band B.hL B.ha B.hc (δ := -d) (by linarith [hd.2])
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ),
      h * (b.C*speed L a d + 2/3*(B.A + B.C*trace L a 0)) < ε :=
    (continuous_id.mul continuous_const).continuousWithinAt
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin,phase_estimates B hd hε,
    b.eventually_gap,B.weight_estimates,he] with h (hh : 0 < h) hp hg hw he' S y z r
  have hy := r.hy
  have h₀ := hw 0 le_rfl
  have hy' := hw (2*y) (by positivity)
  obtain ⟨R,hR,h₁,h₂⟩ := ((eventually_ge_atTop S).and (h₀.2.and hy'.2)).exists
  have hs : gainSum S z ≤ gainSum R z :=
    Finset.sum_le_sum_of_subset_of_nonneg hR (fun i _ _ =>
      r.gain_nonneg (Below.above b hh hg i))
  apply (mul_le_mul_of_nonneg_left hs hh.le).trans
  apply (sharp_sum R hh r (fun i _ => Below.above b hh hg i)).trans
  have h₃ : weight R y ≤ trace L a y + h*B.C*trace L a 0 := by
    apply ((hw y hy).1 R).trans
    have hu := trace_anti B.ha.continuousOn (by simpa using B.m_pos) hy
    have := B.cpos
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ h*B.C by positivity)]
  have hv := Below.slope_upper b hh hg R (right_mem_Icc.mpr hd.1.le)
  rw [correction_eq B.ha.continuousOn B.m_pos hy]
  linarith only [hp.1 R, mul_le_mul_of_nonneg_left hv hy, mul_le_mul_of_nonneg_left h₁ hy,
    mul_le_mul_of_nonneg_left h₂ hy, mul_le_mul_of_nonneg_left h₃ hy,
    mul_le_mul_of_nonneg_left he'.le hy]

end BoundaryControl.Proof.Spectrum.Forward
