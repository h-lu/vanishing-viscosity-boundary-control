module

public import Solution.RightProbe

/-! Every term of the right-hand test response on a spectral window has the same sign. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}


def leverage (Ω E : ℝ) := node Ω E / (radius Ω E*(node Ω E+1)^2*(E+1))

theorem leverage_pos (hΩ : 0 < Ω) (he : 0 < E) : 0 < leverage Ω E := by
  have := node_pos hΩ he
  have := he.trans_le (le_radius Ω E)
  unfold leverage
  positivity

theorem leverage_bound (hΩ : 0 < Ω) (hE : 0 < E) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → r ≤ E → 1 ≤ K * leverage Ω r := by
  have hv := hE.trans_le (le_radius Ω E)
  have hn := node_pos hΩ hE
  refine ⟨radius Ω E*(node Ω E+1)^2*(E+1),by positivity,fun r hr hr' => ?_⟩
  have hu := hr.trans_le (le_radius Ω r)
  have hq := node_gt hΩ hr
  have hx : node Ω r ≤ node Ω E :=
    div_le_div_of_nonneg_right (add_le_add hr' (radius_energy_mono hr.le hr' Ω)) hΩ.le
  have hp := node_pos hΩ hr
  rw [leverage,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hq.le)
  gcongr
  exact radius_energy_mono hr.le hr' Ω

variable (G : Gapped L a c h)

def signedFlux (S : Finset (Level L a c h)) (i : Level L a c h) :=
  residue S i/i.flux * (-i.rightFlux)

include G

theorem signedFlux_limit (i : Level L a c h) :
    Tendsto (fun R => signedFlux (G.window R) i) atTop
      (𝓝 (h*G.H.y 0 L*i.rightFlux^2)) := by
  have hf := i.flux_ne G.H
  have he : -h * G.H.y 0 L * i.flux * i.rightFlux / i.flux * -i.rightFlux =
      h*G.H.y 0 L*i.rightFlux^2 := by field_simp
  rw [← he]
  exact ((residue_limit G i).div_const i.flux).mul_const (-i.rightFlux)

theorem response_term (hΩ : 0 < Ω) (hi : i ∈ S) (T : ℝ) :
    dual S Level.energy Ω h T i / i.flux * Real.exp (-i.energy*T/h) *
      pair L (rightProbe G) i.φ =
      h * leverage Ω i.energy * signedFlux S i * Real.exp (gain S T Ω i.energy/h) := by
  have hp := G.positive i
  have hu := hp.trans_le (le_radius Ω i.energy)
  have hn := node_pos hΩ hp
  have he : dual S Level.energy Ω h T i * Real.exp (-i.energy*T/h) =
      charge S Level.energy Ω i * Real.exp (-node Ω i.energy*(Ω*T/(2*h))) *
      node Ω i.energy / (radius Ω i.energy*(node Ω i.energy+1)^2) := by
    rw [dual_terminal S Level.energy hΩ hp,pulse,reflectOne,charge,Function.comp_apply]
    field_simp
  have hg : -node Ω i.energy*(Ω*T/(2*h)) =
      -(T*(i.energy+radius Ω i.energy)/2)/h := by rw [node]; field_simp
  rw [div_mul_eq_mul_div,he,rightProbe_pair,hg,charge_residue G hi hΩ,gain,
    sub_eq_add_neg,add_div,Real.exp_add]
  unfold leverage signedFlux
  rw [← div_div (node Ω i.energy)]
  ring

theorem response_single (hΩ : 0 < Ω) (hi : i ∈ G.window R) (T : ℝ) :
    h * leverage Ω i.energy * signedFlux (G.window R) i *
      Real.exp (gain (G.window R) T Ω i.energy/h) ≤
      functional (G.window R) (dual (G.window R) Level.energy Ω h T) T (rightProbe G) := by
  rw [← response_term G hΩ hi T,functional]
  refine Finset.single_le_sum (f := fun j : Level L a c h =>
    dual (G.window R) Level.energy Ω h T j / j.flux * Real.exp (-j.energy*T/h) *
      pair L (rightProbe G) j.φ) ?_ hi
  intro j hj
  rw [response_term G hΩ hj T]
  exact (mul_pos (mul_pos (mul_pos G.hh (leverage_pos hΩ (G.positive j)))
    (residue_sign G hj)) (Real.exp_pos _)).le

end BoundaryControl.Proof.Short
