module

public import Solution.PatchLaw

/-! A one-sided quadratic test for the flux at the right boundary. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


def cap (h y r x : ℝ) := (r*(x-y)/h)^2
def residual (h y r v : ℝ) (q : ℝ → ℝ) (x : ℝ) := (q x-v)*cap h y r x - 2*r^2

theorem cap_cont (h y r : ℝ) : Continuous (cap h y r) := by unfold cap; fun_prop

theorem residual_cont (H : Medium L a c h) (y r v : ℝ) :
    ContinuousOn (residual h y r v (Q L a c h)) (Icc 0 L) :=
  ((H.cont.sub continuousOn_const).mul (cap_cont _ _ _).continuousOn).sub continuousOn_const

def projection (y : ℝ) (i : Level L a c h) (f : ℝ → ℝ) := ∫ x in y..L, i.φ x*f x

theorem flux_test (H : Medium L a c h) (hy : y ∈ Icc 0 L) (he : r*(L-y) = h)
    (i : Level L a c h) (v : ℝ) :
    h*i.rightFlux = projection y i (residual h y r v (Q L a c h)) -
      (i.energy-v)*projection y i (cap h y r) := by
  let W := i.flow H
  let g x := 2*r^2*(x-y)/h
  let F x := h*((h*D L i.φ x)*cap h y r x-i.φ x*g x)
  let j := Icc_subset_Icc_left hy.1 (b := L)
  have hc : ContinuousOn F (Icc y L) := (continuousOn_const.mul
    ((W.vc.mul (cap_cont _ _ _).continuousOn).sub (i.cont.mul
      (show ContinuousOn g (Icc 0 L) by unfold g; fun_prop)))).mono j
  have h₁ : ContinuousOn (fun x => i.φ x*residual h y r v (Q L a c h) x) (Icc y L) := (i.cont.mul (residual_cont H y r v)).mono j
  have h₂ : ContinuousOn (fun x => (i.energy-v)*(i.φ x*cap h y r x)) (Icc y L) :=
    (continuousOn_const.mul (i.cont.mul (cap_cont _ _ _).continuousOn)).mono j
  have hd (x : ℝ) (hx : x ∈ Ioo y L) : HasDerivAt F
      (i.φ x*residual h y r v (Q L a c h) x - (i.energy-v)*(i.φ x*cap h y r x)) x := by
    have hk := Ioo_subset_Ioo_left hy.1 hx
    have ha := (((hasDerivAt_id' x).sub_const y).const_mul r).div_const h
    have hb := (((hasDerivAt_id' x).sub_const y).const_mul (2*r^2)).div_const h
    have hp := (((W.dv _ hk).mul (ha.pow 2)).sub ((W.du _ hk).mul hb)).const_mul h
    convert hp using 1 <;> try rfl
    simp only [residual,cap,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    have := H.hh
    field_simp
    ring
  have ha := h₁.intervalIntegrable_of_Icc (μ := volume) hy.2
  have hb := h₂.intervalIntegrable_of_Icc (μ := volume) hy.2
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2 hc hd (ha.sub hb)
  unfold projection
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub ha hb,hj]
  simp [F,cap,g,i.right,he,H.hh.ne',Level.rightFlux]

end BoundaryControl.Proof.Endpoint.Edge
