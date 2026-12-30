module

public import Solution.EdgeBessel

/-! Critical phase bounds at and above the terminal energy and for levels at distance O(h) below it. -/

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


variable (B : Band L a c 0)
include B


theorem low : 0 < m L a := by simpa using B.low

theorem time_pos : 0 < starTime L a := star_pos B.hL B.ha.continuousOn (low B)
theorem slope_pos : 0 < starTime L a - tauReal L a :=
  sub_pos.mpr (tauReal_lt_star B.hL B.ha.continuousOn (low B))

theorem v_pos : 0 < V a L :=
  (low B).trans_le (m_le B.ha.continuousOn (right_mem_Icc.mpr B.hL.le))

theorem at_edge :
    adjusted L a (V a L) = G L a (V a L) - starTime L a * V a L := by
  simp only [adjusted,G,BoundaryControl.d,full_allowed B.hL B.ha.continuousOn le_rfl,
    intervalIntegral.integral_same,mul_zero,sub_zero]

theorem in_Z (hz : V a L ∈ Z L a) : adjusted L a (V a L) = 0 := by
  rw [at_edge B,hz.2,sub_self]

theorem phase_upper (E : ℝ) :
    adjusted L a E ≤ starTime L a * max (V a L-E) 0 := by
  have hx : adjusted L a (V a L) ≤ 0 := by
    rw [at_edge B]
    exact sub_nonpos.mpr (G_le_star B.hL B.ha.continuousOn (low B)
      ⟨m_le B.ha.continuousOn (right_mem_Icc.mpr B.hL.le),le_rfl⟩)
  unfold adjusted at *
  rcases le_total E (V a L) with hl|hl
  · rw [max_eq_left (sub_nonneg.mpr hl)]
    linarith only [hx,A_mono L B.ha.continuousOn hl]
  rw [max_eq_right (sub_nonpos.mpr hl),mul_zero]
  linarith only [hx,A_slope B.hL B.ha.continuousOn (low B) (v_pos B).le hl,
    mul_nonneg (slope_pos B).le (sub_nonneg.mpr hl)]

theorem phase_lower (hz : V a L ∈ Z L a) (he : 0 ≤ E) (hl : E ≤ V a L) :
    (starTime L a - tauReal L a)*(V a L-E) ≤ adjusted L a E := by
  have hx := in_Z B hz
  unfold adjusted at *
  linarith only [hx,A_slope B.hL B.ha.continuousOn (low B) he hl]

theorem weighted_near (hh : 0 < h)
    (hK : 0 ≤ K) (hi : V a L-i.energy ≤ K*h) :
    Endpoint.weighted i ≤ Real.exp (starTime L a*K)*(h*i.rightFlux^2) := by
  have hp : adjusted L a i.energy/h ≤ starTime L a*K := by
    rw [div_le_iff₀ hh,mul_assoc]
    exact (phase_upper B _).trans (mul_le_mul_of_nonneg_left (max_le hi
      (mul_nonneg hK hh.le)) (time_pos B).le)
  unfold Endpoint.weighted Endpoint.charge
  rw [← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp) (by positivity)

end BoundaryControl.Proof.Endpoint.Edge
