module

public import Solution.ProbeTilt

/-! A decaying average of the reflected flux, bounded at each later time by the actual cost at the initial time. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}


def sample (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) (r t : ℝ) :=
  ∑ j ∈ S, b j * (Real.exp (-j.rate*t)/(j.rate+r))

def response (S : Finset (Level L a c h)) (i : Level L a c h) :=
  sample (insert i S) (probe S i)

theorem future_norm (ht : 0 ≤ t) (hr : 0 < r) :
    ‖Real.exp (r*t) • future t hr‖ = ‖kernel r‖ := by
  have hs : inner ℝ (future t hr) (future t hr) =
      inner ℝ (future t hr) (kernel r) := by
    rw [future_inner ht hr (future_ae _ hr),future_inner ht hr (kernel_ae hr)]
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun x hx => by rw [indicator_of_mem hx]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right,hs,
    future_gram ht hr hr,← mul_div_assoc,← Real.exp_add,neg_mul,add_neg_cancel,
    Real.exp_zero,kernel_norm_sq hr,two_mul]

theorem kernel_le_one (hr : 1 ≤ r) : ‖kernel r‖ ≤ 1 := by
  have hp := zero_lt_one.trans_le hr
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,kernel_norm_sq hp,div_le_one (by positivity)]
  linarith

theorem sample_tilt (S : Finset (Level L a c h)) (b : Level L a c h → ℝ)
    (hh : 0 < h) (hs : h ≤ d) (ht : 0 ≤ t) (hr : 0 < r)
    (he : ∀ j ∈ S, d < j.energy) :
    Real.exp (d*t/h) * |sample S b r t| ≤ ‖tilted S b d‖ := by
  have hp : 1 ≤ r+d/h := le_add_of_nonneg_of_le hr.le ((one_le_div hh).mpr hs)
  have h₁ := zero_lt_one.trans_le hp
  let f := Real.exp ((r+d/h)*t) • future t h₁
  have hu : ‖f‖ ≤ 1 := (future_norm ht h₁).trans_le (kernel_le_one hp)
  have h₂ : inner ℝ f (tilted S b d) = Real.exp (d*t/h) * sample S b r t := by
    unfold tilted synth sample f
    rw [inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [real_inner_smul_right,real_inner_smul_left,future_gram ht h₁ (freq_pos hh (he j hj)),
      freq,show j.rate - d/h + (r+d/h) = j.rate + r by ring,mul_left_comm (Real.exp _),
      ← mul_div_assoc (Real.exp _),← Real.exp_add,
      show -(j.rate-d/h)*t = d*t/h + -j.rate*t by ring]
  rw [← abs_of_pos (Real.exp_pos (d*t/h)),← abs_mul,← h₂]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

variable (G : Gapped L a c h)
include G

theorem response_bound {C : ℝ} (hT : 0 ≤ T) (ht : T ≤ t)
    (hr : 0 < r) (U : Lift L a c h r) (hC : 0 ≤ C) (hb : cost L a c h T ≤ ENNReal.ofReal C)
    (S : Finset (Level L a c h)) (i : Level L a c h) (hs : h ≤ i.energy) :
    |response S i r t| ≤ C * Real.sqrt L := by
  obtain ⟨f,hf,hm⟩ := control_moments G.H hr U G.positive hC
    ((cost_antitone G.B.hL G.B.ha hT ht).trans hb)
  have he : inner ℝ (short f) (packet (insert i S) Level.energy h (probe S i)) =
      -response S i r t := by
    rw [packet,inner_sum,response,sample,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [real_inner_smul_right,short_inner _ (kernel_ae (div_pos (G.positive j) G.hh)),
      ← mul_neg]
    exact congrArg (probe S i j * ·) (eq_neg_of_add_eq_zero_left (hm j))
  have hu := abs_real_inner_le_norm (short f) (packet (insert i S) Level.energy h (probe S i))
  rw [he,abs_neg,short_norm,probe_norm G] at hu
  exact hu.trans ((mul_le_of_le_one_right (norm_nonneg _) (G.kernel_small i hs)).trans hf)

end BoundaryControl.Proof.Spectrum.Forward
