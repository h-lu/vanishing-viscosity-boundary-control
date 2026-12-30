module

public import Solution.PoleChoice

/-! Turning the pole product into a lower bound for the physical test functional. -/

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

variable {y : ℝ}

variable {k η θ U : ℝ}


theorem functional_pole (H : Medium L a c h) (U : PoleLift L a c h r k)
    (S : Finset (Level L a c h)) (Ω T : ℝ) :
    functional S (dual S Level.energy Ω h T) T U.ψ =
      h * liftProbe S Level.energy Ω h T r := by
  rw [functional,liftProbe,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [U.moment]
  have := i.flux_ne H
  simp only [div_eq_mul_inv]
  field_simp

theorem absorb_pole {M : ℝ} (hp : 0 < M) (hs : 0 < s) (ht : s < t) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u : ℝ, Real.exp (t/h) ≤ M*u + K →
      Real.exp (s/h) ≤ h*u := by
  filter_upwards [poly_exp_gap ht (2*M) 1,exp_gap (hs.trans ht) (by norm_num : (0:ℝ) < 1/2) K,
    self_mem_nhdsWithin] with h he hc (hh : 0 < h) u hu
  rw [pow_one] at he
  rw [zero_div,Real.exp_zero,mul_one] at hc
  have hv : Real.exp (t/h) ≤ 2*M*u := by linarith only [hc,hu]
  apply le_of_mul_le_mul_left _ (show 0 < 2*M by positivity)
  exact he.le.trans ((mul_le_mul_of_nonneg_left hv hh.le).trans_eq (by ring))

namespace PoleChoice
variable (D : PoleChoice L a c T y ε)

def scale (Ω : ℝ) := baseGain L a c T Ω + D.k*D.r*trace y a 0

theorem scale_pos (hg : 0 < baseGain L a c T Ω) : 0 < D.scale Ω :=
  add_pos_of_pos_of_nonneg hg (mul_nonneg
    (mul_pos (zero_lt_one.trans D.hk) D.hr).le (trace_nonneg _ _ _))

theorem pole_lower (B : Band L a c 0) (J : Timing L a c T Ω)
    (hg : 0 < baseGain L a c T Ω) :
    ∀ᶠ x in stages L a c,
      Real.exp ((D.scale Ω + 5*D.η)/x.h) ≤
        x.h * liftProbe x.set Level.energy Ω x.h T D.r := by
  have h₁ : D.scale Ω + 5*D.η < D.scale Ω + 8*D.η := by linarith [D.hη]
  have h₂ : D.scale Ω + 8*D.η + (D.r+radius Ω D.r)*T/2 <
      grossLimit L a c Ω Ω + D.r * trace L a 0 := by
    unfold scale baseGain
    linarith only [D.boost Ω J]
  have ha := absorb_pole (premium_pos J.hΩ (node_pos J.hΩ D.hr))
    (by linarith only [D.scale_pos hg,D.hη] : 0 < D.scale Ω + 5*D.η) h₁ (defect (node Ω D.r))
  have hb := (gross_limit B Ω J.hΩ.le).add ((weight_limit B (r := 0) le_rfl).const_mul D.r)
  filter_upwards [staged B,hb.eventually_const_le h₂,stage_h.eventually ha] with x hx he hu
  obtain ⟨G⟩ := hx
  apply hu
  apply le_trans _ (lift_probe_lower G.positive (energy_injective _ _ _ _) J.hΩ G.hh
    J.ht.le D.hr (fun i _ => D.below.trans_le (G.energy i)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (pole_product G J.hΩ D.hr D.below x.set)
    (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,show -node Ω D.r*(Ω*T/(2*x.h)) =
    -((D.r+radius Ω D.r)*T/2)/x.h by
      have := J.hΩ
      have := G.hh
      unfold node
      field_simp]
  rw [← add_div,div_le_div_iff_of_pos_right G.hh]
  linarith only [he]

end PoleChoice

end BoundaryControl.Proof.Short
