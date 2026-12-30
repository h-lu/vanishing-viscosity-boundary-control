module

public import Solution.TraceUpper

/-! The shifted variational bound on the diagonal, including the actual potential and the exact test space. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x z δ : ℝ} {a c u v : ℝ → ℝ}

open Dirichlet

theorem pair_sol (hL : 0 < L) (f : Data L) :
    pair L (solution f) (solution f) = ‖green hL f‖^2 := by
  rw [norm_square _ (green_ae hL f),pair]
  simp only [sq]

theorem pair_congr (e : EqOn u v (Icc 0 L)) : pair L u u = pair L v v := by
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with y hy
  rw [e hy]

theorem χ_eval (S : Finset (Level L a c h)) (H : Medium L a c h) (hp : ∀ i : Level L a c h, 0 < (i.energy+z))
    (x : ℝ) (d : Level L a c h → ℝ) :
    h * series S d x ^ 2 ≤ χ S z x * eForm L a c h z (series S d) := by
  rw [series_eForm S d H,series]
  have hi := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => i.φ x / Real.sqrt (i.energy+z)) (fun i => d i * Real.sqrt (i.energy+z))
  have h₁ (i : Level L a c h) : i.φ x / Real.sqrt (i.energy+z) * (d i * Real.sqrt (i.energy+z)) =
      d i * i.φ x := by
    have := Real.sqrt_ne_zero'.mpr (hp i)
    field_simp
  have h₂ (i : Level L a c h) : (d i * Real.sqrt (i.energy+z))^2 = (i.energy+z) * d i ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (hp i).le,mul_comm]
  simp only [h₁,h₂] at hi
  apply le_trans (mul_le_mul_of_nonneg_left hi H.hh.le)
  rw [← mul_assoc]
  apply le_of_eq
  congr 1
  rw [Finset.mul_sum,χ]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow,Real.sq_sqrt (hp i).le]
  ring

theorem shifted_gt (H : Medium L a c h)
    (hp : ∀ i : Level L a c h, 0 < i.energy+z)
    (hx : x ∈ Icc 0 L) {r : ℝ} (hu : Smooth L u) (hl : u 0 = 0) (hr : u L = 0)
    (hc : r * eForm L a c h z u < h * u x ^ 2) :
    ∃ S : Finset (Level L a c h), r < χ S z x := by
  by_contra! hn
  have hs (S : Finset (Level L a c h)) (d : Level L a c h → ℝ) :
      h * series S d x ^ 2 ≤ r * eForm L a c h z (series S d) := by
    apply le_trans (χ_eval S H hp x d)
    apply mul_le_mul_of_nonneg_right (hn S)
    rw [series_eForm S d H]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
  let A := fun v : ℝ → ℝ => h*v x^2 - (r*z)*pair L v v
  have hA : Continuous (fun f : Data L => A (solution f)) := by
    simp only [A,pair_sol H.hL]
    exact (continuous_const.mul ((point_cont H.hL hx).pow 2)).sub
      (continuous_const.mul ((green H.hL).continuous.norm.pow 2))
  have hb : A u ≤ r * form L a c h u u := by
    refine extend_form H A (fun he => by unfold A; rw [pair_congr he,he hx])
      hA (fun S d => ?_) hu hl hr
    specialize hs S d
    unfold A
    unfold eForm at hs
    linarith
  unfold A at hb
  unfold eForm at hc
  linarith

end BoundaryControl.Proof.Spectrum
