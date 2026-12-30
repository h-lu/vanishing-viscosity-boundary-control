module

public import Solution.RightFactor

/-! An absolute estimate on a single term of the signed interpolation sum, measured from the right. -/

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

variable {σ K : ℝ} {z : ℂ}
open Contour


theorem scaled_square (hh : 0 < h) (hh' : h ≤ 1) (he : 0 < E) (hd : 0 < δ)
    (hr : r ≤ s-δ*E) :
    E^2 * Real.exp (r/h) ≤ (2/δ)*(2/(δ/2))^2*Real.exp (s/h)*(h/E) := by
  have hx : h*E ≤ 2/δ * Real.exp (δ/2*E/h) := by
    have he' : h*E ≤ E/h := by
      rw [le_div_iff₀ hh]
      nlinarith [mul_le_of_le_one_left he.le hh',mul_le_of_le_one_right (mul_pos hh he).le hh']
    apply he'.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have ht := Real.add_one_le_exp (δ/2*E/h)
    rw [div_mul_eq_mul_div,show E*δ/h = 2*(δ/2*E/h) by ring]
    linarith
  have hw := exp_weight hh he (half_pos hd)
    (show r+δ/2*E ≤ s-δ/2*E by linarith)
  calc
    _ = h*E * (E/h * Real.exp (r/h)) := by field_simp
    _ ≤ 2/δ * Real.exp (δ/2*E/h) * (E/h * Real.exp (r/h)) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = 2/δ * (E/h * Real.exp ((r+δ/2*E)/h)) := by rw [add_div,Real.exp_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2/δ)).trans_eq (by ring)

def termAt (A : SetUp S T Ω σ) (x : ℝ) (z : ℂ) (i : Level L a c h) :=
  A.A.source T (fun z => A.G.H.Y z x) i / ((i.energy:ℂ)-z)

theorem term_estimate (G : Gapped L a c h) (J : Timing L a c T Ω)
    (hs : spanLimit L a c Ω < σ) (ht : σ < T)
    (A : SetUp (G.window R) T Ω σ) (hi : i ∈ G.window R) (hx : x ∈ Icc 0 L) (hz : z.re = 0) :
    ‖termAt A x z i‖ ≤ h * G.B.pref^2 * i.rightFlux^2 *
      Real.exp ((P L a + (P L a-P x a))/h) *
      Real.exp ((gain (G.window R) T Ω i.energy + loss L a c T Ω)/h) *
      (smoothFactor (Band.gap L a 0)*i.energy) := by
  have hd := damp_budget J G.hh hs ht (G.positive i)
    (gross (G.window R) Ω (radius Ω i.energy))
  have hv : A.v ≤ Ω := by linarith [A.gap,A.hΩ]
  have hu := denom_estimate G.B.gap_pos (G.energy i) (A.M.normU A.A hv i) hz
  have he := residue_Y G hi hx
  have hp := smoothFactor_nonneg (Band.gap L a 0)
  have hh := G.hh
  have hn := G.positive i
  have hb := mul_le_mul (mul_le_mul he hd (by positivity) (by positivity)) hu
    (by positivity) (by positivity)
  rw [termAt,Multiplier.source,norm_div,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,charge_residue G hi J.hΩ,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact le_trans (le_of_eq (by ring : _ = |residue (G.window R) i| * ‖G.H.Y i.energy x‖ *
    (Real.exp (gross (G.window R) Ω (radius Ω i.energy)/h) * ‖damp ((T-σ)/h) i.energy‖ *
     ‖damp (σ*Ω/(2*h)) (node Ω i.energy)‖) *
     (‖A.A.U (radius Ω i.energy)*smooth i.energy^2‖⁻¹ * ‖(i.energy:ℂ)-z‖⁻¹))) hb

end BoundaryControl.Proof.Short
