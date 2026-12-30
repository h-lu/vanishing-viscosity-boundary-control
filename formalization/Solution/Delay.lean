module

public import Solution.Reflection
public import Solution.TraceLower

/-! A delay limit for the reflection factors selected from the elliptic spectrum. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

open HalfLine

variable {s μ t : ℝ}

theorem log_bounds (hh : 0 < h) (hs : 0 < s) (hm : 0 < μ)
    (hl : μ ≤ E) (ht : s*h < μ) :
    0 < factor (E/h) s ∧
    (-2*s*μ/(μ-s*h))*(h/E) ≤ Real.log (factor (E/h) s) ∧
    Real.log (factor (E/h) s) ≤ (-2*s*μ/(μ+s*h))*(h/E) := by
  have hp := hm.trans_le hl
  have ht' := ht.trans_le hl
  have hd := sub_pos.mpr ht
  have he := sub_pos.mpr ht'
  rw [show factor (E/h) s = (E-s*h)/(E+s*h) by
    unfold factor
    rw [div_sub' hh.ne',div_add' E s h hh.ne',div_div_div_cancel_right₀ hh.ne',mul_comm h s]]
  have hq : 0 < (E-s*h)/(E+s*h) := by positivity
  refine ⟨hq,le_trans ?_ (Real.one_sub_inv_le_log_of_pos hq),
    (Real.log_le_sub_one_of_pos hq).trans ?_⟩
  · rw [inv_div]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ s^2*h^2 by positivity)]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ s^2*h^2 by positivity)]

theorem prod_bounds (S : Finset (Level L a c h))
    (hh : 0 < h) (hs : 0 < s) (hm : 0 < μ)
    (hl : ∀ i : Level L a c h, μ ≤ i.energy) (ht : s*h < μ) :
    Real.exp ((-2*s*μ/(μ-s*h)) * mass S) ≤ product S Level.rate s ∧
    product S Level.rate s ≤ Real.exp ((-2*s*μ/(μ+s*h)) * mass S) := by
  have hb (i : Level L a c h) := log_bounds hh hs hm (hl i) ht
  have hp : 0 < product S Level.rate s := Finset.prod_pos fun i _ => (hb i).1
  rw [← Real.le_log_iff_exp_le hp,← Real.log_le_iff_le_exp hp,product,
    Real.log_prod (f := fun i : Level L a c h => factor i.rate s) (fun i _ => (hb i).1.ne'),mass, Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (hb i).2.1,Finset.sum_le_sum fun i _ => (hb i).2.2⟩

theorem prod_delay (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a)
    {F : (h : ℝ) → Finset (Level L a c h)}
    (hf : Tendsto (fun h => mass (F h)) (𝓝[>] (0:ℝ)) (𝓝 t)) (hs : 0 < s) :
    Tendsto (fun h => product (F h) Level.rate s) (𝓝[>] (0:ℝ))
      (𝓝 (Real.exp (-s * (2*t)))) := by
  let b := m L a/2
  have hb : 0 < b := half_pos hm
  have hc' (z : ℝ) : Tendsto (fun h => -2*s*b/(b+z*h)) (𝓝[>] (0:ℝ)) (𝓝 (-2*s)) := by
    have hd : ContinuousAt (fun h => -2*s*b/(b+z*h)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by simpa using hb.ne')
    have he : -2*s*b/(b+z*0) = -2*s := by rw [mul_zero,add_zero,mul_div_cancel_right₀ _ hb.ne']
    have hh := hd.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
    rwa [he] at hh
  have bound (z : ℝ) : Tendsto (fun h => Real.exp ((-2*s*b/(b+z*h)) * mass (F h)))
      (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-s * (2*t)))) := by
    rw [show -s*(2*t) = (-2*s)*t by ring]
    exact ((hc' z).mul hf).rexp
  have hq : ∀ᶠ h in 𝓝[>] (0:ℝ), s*h < b :=
    (continuous_const.mul continuous_id).continuousWithinAt (gt_mem_nhds (by simpa using hb))
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ),
      Real.exp ((-2*s*b/(b+ -s*h)) * mass (F h)) ≤ product (F h) Level.rate s ∧
      product (F h) Level.rate s ≤ Real.exp ((-2*s*b/(b+s*h)) * mass (F h)) := by
    filter_upwards [self_mem_nhdsWithin, hq,energy_gap hL ha hc (half_lt_self hm)]
      with h (hh : 0 < h) hq' hg
    rw [neg_mul s h,← sub_eq_add_neg]
    exact prod_bounds (F h) hh hs hb hg hq'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (bound (-s)) (bound s)
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end BoundaryControl.Proof.Spectrum
