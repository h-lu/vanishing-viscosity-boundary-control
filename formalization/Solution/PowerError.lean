module

public import Solution.RayDiscrepancy

/-! An input-independent estimate for the error in squared norms and its vanishing by dominated convergence. -/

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

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}


def err (F G : ℝ → ℂ → ℂ) (C : ℝ) :=
  ((∫ X, discrepancy F G (1+I) X ∂HalfLine.measure) +
    (∫ X, discrepancy F G (1-I) X ∂HalfLine.measure)) * (2*C)

theorem power_error (H : Envelope F C r) (J : Envelope G C r) (g : HalfLine.Space) :
    |power F g-power G g| ≤ err F G C * ‖g‖^2 := by
  rw [power,power,← integral_sub (H.power_int g) (J.power_int g),err,
    ← integral_add (discrepancy_int H J up) (discrepancy_int H J down),
    ← integral_mul_const,← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae ((H.power_int g).sub (J.power_int g)).abs
    ((((discrepancy_int H J up).add (discrepancy_int H J down)).mul_const (2*C)).mul_const (‖g‖^2))
  filter_upwards [pos_ae] with X hx
  rw [Pi.sub_apply,Pi.add_apply,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have ht := (abs_norm_sub_norm_le _ _).trans (output_error H J g hx.le)
  apply (mul_le_mul (add_le_add (H.output_constant g hx.le) (J.output_constant g hx.le))
    ht (abs_nonneg _) (by have := H.hC; positivity)).trans_eq
  ring

variable {ι : Type} {l : Filter ι} [IsCountablyGenerated l] {K₁ : ι → ℝ → ℂ → ℂ}

structure Approaches (l : Filter ι) (K₁ : ι → ℝ → ℂ → ℂ)
    (F : ℝ → ℂ → ℂ) (C r : ℝ) : Prop where
  limit : Envelope F C r
  bounds : ∀ᶠ i in l, Envelope (K₁ i) C r
  tends : ∀ {X v z}, 0 < X → Ray 1 v z → Tendsto (fun i => K₁ i X z) l (𝓝 (F X z))

namespace Approaches
variable (H : Approaches l K₁ F C r)
include H

theorem near (hX : 0 < X) (hu : Direction u) :
    Tendsto (fun i => discrepancy (K₁ i) F u X) l (𝓝 0) := by
  have he : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) ∂HalfLine.measure := by simp
  conv_rhs => rw [he]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun v => 2*C*Real.exp (-r*X)*Real.exp (-v))
    (H.bounds.mono fun _ h => (delta_int h H.limit hX.le hu).aestronglyMeasurable)
    (H.bounds.mono fun _ h => delta_bound h H.limit hX.le hu) (unit_int.const_mul _)
  filter_upwards [pos_ae] with v hv
  simpa [delta] using! ((H.tends hX (hu.ray hv.le)).sub_const (F X (route u v))).norm

theorem discrepancy_zero (hu : Direction u) :
    Tendsto (fun i => ∫ X, discrepancy (K₁ i) F u X ∂HalfLine.measure) l (𝓝 0) := by
  have he : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) ∂HalfLine.measure := by simp
  conv_rhs => rw [he]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun X => 2*C*Real.exp (-r*X))
    (H.bounds.mono fun _ h => (discrepancy_int h H.limit hu).aestronglyMeasurable)
    (H.bounds.mono fun _ h => discrepancy_bound h H.limit hu)
    ((exp_int H.limit.hr).const_mul _)
  exact pos_ae.mono fun _ h => H.near h hu

theorem err_zero : Tendsto (fun i => err (K₁ i) F C) l (𝓝 0) := by
  simpa using! ((H.discrepancy_zero up).add (H.discrepancy_zero down)).mul_const (2*C)

theorem compare (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ g : HalfLine.Space, |power (K₁ i) g-power F g| ≤ ε*‖g‖^2 := by
  filter_upwards [H.bounds,H.err_zero.eventually_le_const hε] with i hb he g
  exact (power_error hb H.limit g).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

end Approaches

end BoundaryControl.Proof.Critical
