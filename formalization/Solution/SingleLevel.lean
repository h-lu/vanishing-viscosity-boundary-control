module

public import Solution.RightSign

/-! An individual level gives a lower bound on the true control cost without an assumption on spectral spacing. -/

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


namespace Band

variable (B : Band L a c 0)

def testFactor (R K : ℝ) := 2*R*(R+1)*Real.sqrt L*B.lowerFactor R K

theorem testFactor_pos (hr : 0 < R) (K : ℝ) : 0 < B.testFactor R K := by
  have := B.hL
  have := B.lowerFactor_pos R K
  unfold testFactor
  positivity

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


theorem isolated_cost {C : ℝ} (ha : Negative L a)
    (hc : ∀ x ∈ Icc 0 L, 0 ≤ 1+h*c x) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hb : cost L a c h T ≤ ENNReal.ofReal C)
    (i : Level L a c h) (hl : h ≤ i.energy) (hh : h ≤ 1) (hh' : h ≤ L)
    (hk : ∀ t ∈ Icc 0 L, p a t ≤ K) (hr : i.energy ≤ R) :
    h^2 * i.rightFlux^2 * Real.exp ((P L a + A L a i.energy - T*i.energy)/h)
      ≤ G.B.testFactor R K * C := by
  have he := G.positive i
  have hm := G.B.lowerFactor_pos R K
  have hv := G.test_isolate ha hc hT hC hb i hl
  have hd := G.det_lower hh hh' hk he.le hr
  calc
    _ = (h^2 * i.rightFlux^2 * Real.exp (-i.energy*T/h) * Real.exp (P L a/h)) *
        Real.exp (A L a i.energy/h) := by
      rw [sub_div,add_div,sub_eq_add_neg,Real.exp_add,Real.exp_add,
        show -(T*i.energy/h) = -i.energy*T/h by ring]
      ring
    _ ≤ (h^2 * i.rightFlux^2 * Real.exp (-i.energy*T/h) * Real.exp (P L a/h)) *
        (G.B.lowerFactor R K * G.H.y (-i.energy) L) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (2*i.energy*(i.energy+1)*G.B.lowerFactor R K*Real.exp (P L a/h)) *
        (h/(2*i.energy) * G.density i T) := by
      unfold density
      field_simp
    _ ≤ (2*i.energy*(i.energy+1)*G.B.lowerFactor R K*Real.exp (P L a/h)) *
        (Real.sqrt L * Real.exp (-P L a/h) * C) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 2*i.energy*(i.energy+1)*Real.sqrt L*G.B.lowerFactor R K*C := by
      rw [neg_div,Real.exp_neg]
      field_simp
    _ ≤ _ := by
      unfold Band.testFactor
      have := he.trans_le hr
      gcongr

end Gapped

end BoundaryControl.Proof.Spectrum
