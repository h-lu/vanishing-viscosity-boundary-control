module

public import Solution.RayLog

/-! A Weyl estimate for every finite product of reflection factors on both rays. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x d y t E : ℝ} {z : ℂ} {a c : ℝ → ℝ}

def corr (a : ℝ → ℝ) (y x : ℝ) :=
  (rootInv a 0 x - 2 * rootInv a y x + rootInv a (2*y) x) / 3

def correction (L : ℝ) (a : ℝ → ℝ) (y : ℝ) := ∫ x, corr a y x ∂dx L

theorem corr_cont (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) (hy : 0 ≤ y) :
    ContinuousOn (corr a y) (Icc 0 L) :=
  (((rootInv_cont ha (z := 0) (by positivity)).sub
    (continuousOn_const.mul (rootInv_cont ha (z := y) (by positivity)))).add
      (rootInv_cont ha (z := 2*y) (by positivity))).div_const _

theorem correction_eq (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a) (hy : 0 ≤ y) :
    correction L a y = (trace L a 0 - 2 * trace L a y + trace L a (2*y)) / 3 := by
  have hi (t : ℝ) (ht : 0 ≤ t) := integrable_dx (rootInv_cont ha (z := t) (by positivity))
  unfold correction corr trace
  rw [integral_div,integral_add ((hi 0 le_rfl).sub' ((hi y hy).const_mul 2))
    (hi _ (by positivity)),integral_sub (hi 0 le_rfl) ((hi y hy).const_mul _),
    integral_const_mul]

theorem trace_nonneg (L : ℝ) (a : ℝ → ℝ) (t : ℝ) : 0 ≤ trace L a t :=
  integral_nonneg fun _ => by unfold rootInv root; positivity

theorem trace_anti (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a + t) (ht : t ≤ y) :
    trace L a y ≤ trace L a t := by
  refine integral_mono_ae (integrable_dx (rootInv_cont ha (hm.trans_le (add_le_add_right ht _))))
    (integrable_dx (rootInv_cont ha hm)) ?_
  filter_upwards [ae_Icc L] with x hx
  exact inv_anti₀ (mul_pos (by norm_num) (root_pos ha hm hx))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right ht _)) (by norm_num))

def tilt (t d : ℝ) := 2 + 4*d^2/t^2

theorem tilt_nonneg (t d : ℝ) : 0 ≤ tilt t d := by unfold tilt; positivity

private theorem sym_le (ht : 0 < t) (hd : 0 < d) (hs : d ≤ t/2) (he : t ≤ E) :
    (E+d)⁻¹+(E-d)⁻¹ ≤ tilt t d * E⁻¹ := by
  have hp := ht.trans_le he
  have hm : 0 < E-d := by linarith
  have hq : t^2 ≤ 2*(E+d)*(E-d) := by nlinarith
  unfold tilt
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg d)]

def gainSum (S : Finset (Level L a c h)) (z : ℂ) := ∑ i ∈ S, gain i.energy z

theorem ray_sum (S : Finset (Level L a c h)) (hh : 0 < h) (r : Ray d y z)
    (ht : 0 < t) (hs : d ≤ t/2) (he : ∀ i : Level L a c h, t ≤ i.energy) :
    h * gainSum S z ≤ (d+y) * (tilt t d * weight S 0) -
      y/3 * (weight S 0 - 2 * weight S y + weight S (2*y)) := by
  simp only [gainSum,weight,add_zero,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have le : d < i.energy := by linarith [he i]
  apply (mul_le_mul_of_nonneg_left (r.gain_le le) hh.le).trans
  have hle := sym_le ht r.hd hs (he i)
  have hd := r.hd
  have hy := r.hy
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ h*(d+y) by positivity)]

namespace Band

variable (B : Band L a c 0)

def slope (h d : ℝ) :=
  tilt (gap L a 0) d * ((1+h*B.C)*trace L a 0) +
    h*(2/3)*(B.A + B.C*trace L a 0)

theorem slope_cont : Continuous (fun p : ℝ × ℝ => B.slope p.1 p.2) := by
  unfold slope tilt
  fun_prop

theorem slope_zero : B.slope 0 0 = tauReal L a := by
  simp [slope,tilt,trace_zero]

include B in
theorem m_pos : 0 < m L a := by simpa using B.low

include B in
theorem eventually_energy :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h, gap L a 0 ≤ i.energy := by
  filter_upwards [B.eventually_gap,self_mem_nhdsWithin] with h hb (hh : 0 < h) i
  exact i.energy_lower (B.medium hh) (fun x hx => by simpa using hb x hx)

theorem gain_estimates :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (S : Finset (Level L a c h)) {d y : ℝ} {z : ℂ},
      Ray d y z → d ≤ gap L a 0 / 2 →
      h * gainSum S z ≤ (d+y)*B.slope h d - y * correction L a y := by
  classical
  filter_upwards [B.eventually_energy,B.weight_estimates,self_mem_nhdsWithin] with
    h he hw (hh : 0 < h) S d y z r hd
  have hy := r.hy
  have h₀ := hw 0 le_rfl
  have hy' := hw (2*y) (by positivity)
  obtain ⟨R,hR,h₁,h₂⟩ := ((eventually_ge_atTop S).and (h₀.2.and hy'.2)).exists
  have hs : gainSum S z ≤ gainSum R z :=
    Finset.sum_le_sum_of_subset_of_nonneg hR fun i _ _ =>
      r.gain_nonneg (by linarith [he i,B.gap_pos])
  apply (mul_le_mul_of_nonneg_left hs hh.le).trans
  apply (ray_sum R hh r B.gap_pos hd he).trans
  have hp := r.hd
  have ht := tilt_nonneg (gap L a 0) d
  have ht' := trace_nonneg L a 0
  have hc := B.cpos
  have ha := B.a_pos
  have h₃ : weight R y ≤ trace L a y + h*B.C*trace L a 0 := by
    apply ((hw y hy).1 R).trans
    have hu := trace_anti B.ha.continuousOn (by simpa using B.m_pos) hy
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ h*B.C by positivity)]
  rw [slope,correction_eq B.ha.continuousOn B.m_pos hy]
  linarith only [mul_le_mul_of_nonneg_left (h₀.1 R) (show 0 ≤ (d+y)*tilt (gap L a 0) d by positivity),
    mul_le_mul_of_nonneg_left h₁ hy, mul_le_mul_of_nonneg_left h₂ hy,
    mul_le_mul_of_nonneg_left h₃ hy,show 0 ≤ d*h*(B.A+B.C*trace L a 0) by positivity]

end Band

end BoundaryControl.Proof.Spectrum
