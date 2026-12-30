module

public import Solution.RightMoment

/-! Coherent signs for reflected kernels. The pivot sign is retained through the increasing spectral windows. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K : ℝ}
open HalfLine
variable {u : Modes L a c h} {b : Level L a c h → ℝ}

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


open scoped Classical

def density (i : Level L a c h) (T : ℝ) :=
  G.H.y (-i.energy) L * i.rightFlux^2 * Real.exp (-i.energy*T/h) * (h/(i.energy+1))

theorem density_pos (i : Level L a c h) (T : ℝ) : 0 < G.density i T := by
  have he := G.positive i
  have hy := G.y_pos he.le
  have hh := G.hh
  have hr := G.right_ne i
  unfold density
  positivity

theorem multiplier_real (i : Level L a c h) :
    Tendsto (fun R => multiplier (G.window R) i) atTop
      (𝓝 (-G.H.y (-i.energy) L * i.flux * i.rightFlux)) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (G.multiplier_limit i)
  rw [G.det_negative (G.positive i).le] at ht
  simpa only [Function.comp_def,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re]
    using ht

def part (S : Finset (Level L a c h)) (i : Level L a c h) (T : ℝ) :=
  multiplier S i / i.flux * moment i T

theorem part_limit (i : Level L a c h) (T : ℝ) :
    Tendsto (fun R => part (G.window R) i T) atTop (𝓝 (G.density i T)) := by
  have ht := ((G.multiplier_real i).div_const i.flux).mul_const (moment i T)
  have he : -G.H.y (-i.energy) L * i.flux * i.rightFlux / i.flux * moment i T =
      G.density i T := by
    have hf := i.flux_ne G.H
    unfold density moment
    field_simp
  rw [he] at ht
  exact ht

theorem part_nonneg (hi : i ∈ G.window R) (T : ℝ) : 0 ≤ part (G.window R) i T := by
  have hv := (G.part_limit i T).mul_const (part (G.window R) i T)
  apply nonneg_of_mul_nonneg_right _ (G.density_pos i T)
  apply ge_of_tendsto hv
  filter_upwards [eventually_ge_atTop R] with r hr
  have hs := G.window_sign hi hr
  exact (show 0 ≤ multiplier (G.window r) i * multiplier (G.window R) i *
    (moment i T / i.flux)^2 from mul_nonneg hs.le (sq_nonneg _)).trans_eq
      (by unfold part; ring)

theorem test_isolate {C : ℝ} (ha : Negative L a) (hc : ∀ x ∈ Icc 0 L, 0 ≤ 1+h*c x)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hb : cost L a c h T ≤ ENNReal.ofReal C)
    (i : Level L a c h) (hl : h ≤ i.energy) :
    h/(2*i.energy) * G.density i T ≤ Real.sqrt L * Real.exp (-P L a/h) * C := by
  apply le_of_tendsto ((G.part_limit i T).const_mul (h/(2*i.energy)))
  filter_upwards [eventually_gt_atTop i.energy] with R hR
  have hi := G.mem_window.mpr hR
  let b := entry (G.window R) Level.energy i
  have hn : ‖packet (G.window R) Level.energy h b‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [G.reversed_norm _ hi,← G.kernel_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.kernel_small i hl) _
  have he (j : Level L a c h) : b j / j.flux * moment j T =
      h/(j.energy+i.energy)*part (G.window R) j T := by
    rw [show b j = _ from G.reversed_coefficient _ i j,part]
    ring
  have hsum := G.test_bound ha hc hT hC hb (G.window R) b
  simp_rw [he] at hsum
  rw [two_mul]
  refine le_trans (Finset.single_le_sum (f := fun j =>
    h/(j.energy+i.energy)*part (G.window R) j T) ?_ hi) ?_
  · intro j hj
    exact mul_nonneg (div_pos G.hh (add_pos (G.positive _) (G.positive _))).le
      (G.part_nonneg hj T)
  · exact hsum.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC hn)
      (by positivity))

end Gapped

end BoundaryControl.Proof.Spectrum
