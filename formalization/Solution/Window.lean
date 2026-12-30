module

public import Solution.Strip
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Finite spectral windows and summability from the uniform trace estimate, for a potential bounded below by half the drift minimum. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

structure Gapped (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) where
  B : Band L a c 0
  hh : 0 < h
  bound : ∀ y ∈ Icc 0 L, Band.gap L a 0 ≤ Q L a c h y + 0

theorem gapped_eventually (B : Band L a c 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (Gapped L a c h) := by
  filter_upwards [self_mem_nhdsWithin,B.eventually_gap] with h (hh : 0 < h) hb
  exact ⟨⟨B,hh,hb⟩⟩

theorem trace_high (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hr : 0 < R) :
    trace L a R ≤ L * (2 * Real.sqrt R)⁻¹ := by
  have hm := m_nonneg hL ha
  rw [← int_const_dx hL.le]
  apply integral_mono_ae (integrable_dx (rootInv_cont ha (by positivity))) (integrable_const _)
  filter_upwards [ae_Icc L] with y hy
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))) (by norm_num))

namespace Gapped

open Determinant

variable (G : Gapped L a c h)

include G in
theorem H : Medium L a c h := G.B.medium G.hh

include G in
theorem energy (i : Level L a c h) : Band.gap L a 0 ≤ i.energy :=
  i.energy_lower G.H (fun x hx => by simpa using G.bound x hx)

include G in
theorem positive (i : Level L a c h) : 0 < i.energy := G.B.gap_pos.trans_le (G.energy i)

theorem weight_bound (S : Finset (Level L a c h)) (hr : 0 ≤ R) :
    weight S R ≤ (1+h*G.B.C)*trace L a R :=
  G.B.weight_upper G.hh G.bound S hr

include G in
theorem summable : Summable (fun i : Level L a c h => i.energy⁻¹) := by
  apply summable_of_sum_le (fun i => (inv_pos.mpr (G.positive i)).le)
    (c := (1+h*G.B.C)*trace L a 0/h)
  intro S
  rw [le_div_iff₀ G.hh,mul_comm,Finset.mul_sum]
  simpa only [weight,add_zero,div_eq_mul_inv] using G.weight_bound S (R := 0) le_rfl

include G in
theorem finite (R : ℝ) : {i : Level L a c h | i.energy < R}.Finite := by
  have ht := G.summable.tendsto_cofinite_zero.eventually_lt_const
    (inv_pos.mpr (show 0 < |R|+1 by positivity))
  apply (mem_cofinite.mp ht).subset
  intro i hi
  change ¬ i.energy⁻¹ < (|R|+1)⁻¹
  exact (inv_anti₀ (G.positive i) (le_trans (le_of_lt hi) (by linarith [le_abs_self R]))).not_gt

def window (R : ℝ) : Finset (Level L a c h) := (G.finite R).toFinset

theorem mem_window : i ∈ G.window R ↔ i.energy < R := Set.Finite.mem_toFinset _

open scoped Classical in
theorem cofinal : Tendsto G.window atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · exact fun _ _ he _ hi => G.mem_window.mpr ((G.mem_window.mp hi).trans_le he)
  · exact fun i => ⟨i.energy+1,G.mem_window.mpr (by linarith)⟩

include G in
theorem product_exists (z : ℂ) :
    Multipliable (fun i : Level L a c h => atom i.energy z) := by
  apply multipliable_one_sub_of_summable (f := fun i : Level L a c h => z/i.energy)
  apply (G.summable.mul_left ‖z‖).congr
  intro i
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (G.positive i),div_eq_mul_inv]


theorem guard_bound (hr : 0 < R) (z : ℂ) :
    ‖guardProd (G.window R) R z - 1‖ ≤
      Real.exp ((2*‖z‖/h)*((1+h*G.B.C)*(L*(2*Real.sqrt R)⁻¹))) - 1 := by
  have hh := G.hh
  have hc := G.B.cpos
  let u := fun i : Level L a c h => -((i.energy:ℂ)*z/(R:ℂ)^2)
  have h₁ (i : Level L a c h) (hi : i ∈ G.window R) :
      ‖u i‖ ≤ 2*‖z‖/h * (h/(i.energy+R)) := by
    have hp := G.positive i
    have he := G.mem_window.mp hi
    unfold u
    rw [norm_neg,norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hr]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show i.energy*(i.energy+R) ≤ 2*R^2 by nlinarith)
      (norm_nonneg z)]
  refine ((G.window R).norm_prod_one_add_sub_one_le u).trans ?_
  rw [sub_le_sub_iff_right,Real.exp_le_exp]
  apply (Finset.sum_le_sum h₁).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (G.weight_bound _ hr.le).trans (mul_le_mul_of_nonneg_left
    (trace_high G.B.hL G.B.ha.continuousOn hr) (by positivity))

theorem guard_limit (z : ℂ) :
    Tendsto (fun R => guardProd (G.window R) R z) atTop (𝓝 1) := by
  have ht : Tendsto (fun R : ℝ => (2*Real.sqrt R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num))
  have hb := (((ht.const_mul L).const_mul (1+h*G.B.C)).const_mul (2*‖z‖/h)).rexp.sub_const 1
  simp only [mul_zero,Real.exp_zero,sub_self] at hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr using G.guard_bound hr z

end Gapped

end BoundaryControl.Proof.Spectrum
