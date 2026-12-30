module

public import Solution.TailNorm

/-! Flux suppression by an interval of length proportional to the square root of the energy drop. -/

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


theorem long_growth (U : Flow ((T+2)*r) h q u w) (ht : 0 < T) (hr : 0 < r) (hh : 0 < h)
    (hs : h ≤ r^2) (hu : u 0 = 0) (hw : w 0 = 1)
    (hq : ∀ x ∈ Icc 0 ((T+2)*r), (r/2)^2 ≤ q x)
    (hx : x ∈ Icc ((T+1)*r) ((T+2)*r)) :
    Real.exp (T*r^2/h)/r^2 ≤ u x^2 := by
  have hj := mul_pos ht hr
  have he := lower_growth U (by positivity) hh hu hw hq
    (show r ∈ Icc 0 ((T+2)*r) from ⟨hr.le,by linarith⟩) ⟨by linarith [hx.1],hx.2⟩
  have h₁ : 1/r ≤ r/h := by rw [div_le_div_iff₀ hr hh]; linarith
  have h₂ : T*r^2/h/2 ≤ r/2*(x-r)/h := by
    field_simp
    linarith only [hx.1]
  have h₃ := (mul_le_mul h₁ (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le
    (by positivity)).trans he
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h₃ 2)
  rw [mul_pow,div_pow,one_pow,sq (Real.exp _),← Real.exp_add,add_halves]
  exact le_of_eq (by ring)

theorem long_suppression (G : Gapped L a c h) (i : Level L a c h)
    (hr : 0 < r) (he : V a L-i.energy = r^2) (hs : h ≤ r^2)
    (hl : (starTime L a+2)*r ≤ L)
    (hq : ∀ x ∈ Icc (L-(starTime L a+2)*r) L, (r/2)^2 ≤ Q L a c h x - i.energy) :
    Endpoint.charge i ≤ r := by
  let T := starTime L a
  have ht : 0 < T := time_pos G.B
  let U := ((i.flow G.H).rev.scale i.rightFlux⁻¹).mono hl
  have hu : i.rightFlux⁻¹ * -i.φ (L-0) = 0 := by rw [sub_zero,i.right,neg_zero,mul_zero]
  have hw : i.rightFlux⁻¹ * (h*D L i.φ (L-0)) = 1 := by
    rw [sub_zero,← Level.rightFlux,inv_mul_cancel₀ (G.right_ne i)]
  have hj (t) (hx : t ∈ Icc 0 ((T+2)*r)) : (r/2)^2 ≤ Q L a c h (L-t)-i.energy :=
    hq _ ⟨sub_le_sub_left hx.2 _,sub_le_self _ hx.1⟩
  have hm (x) (hx : x ∈ Icc (L-(T+2)*r) (L-(T+1)*r)) :
      Endpoint.charge i/r^2 ≤ i.φ x^2 := by
    have hx' : L-x ∈ Icc ((T+1)*r) ((T+2)*r) := by constructor <;> linarith [hx.1,hx.2]
    have ha := long_growth U ht hr G.hh hs hu hw hj hx'
    rw [sub_sub_cancel,mul_pow,inv_pow,neg_sq,inv_mul_eq_div,
      le_div_iff₀ (sq_pos_of_ne_zero (G.right_ne i))] at ha
    have hb := phase_upper G.B i.energy
    rw [he,max_eq_left (sq_nonneg _)] at hb
    unfold Endpoint.charge
    rw [mul_div_assoc,mul_comm]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hb G.hh.le))
      (sq_nonneg r)) (sq_nonneg i.rightFlux)).trans ha
  have hn := sub_bound i (sub_nonneg.mpr hl) (sub_le_self L (by positivity :
    0 ≤ (T+1)*r)) (by linarith) hm
  rw [show L-(T+1)*r-(L-(T+2)*r) = r by ring,← mul_div_assoc,div_le_iff₀ (by positivity),
    one_mul,sq] at hn
  exact le_of_mul_le_mul_left hn hr

end BoundaryControl.Proof.Endpoint.Edge
