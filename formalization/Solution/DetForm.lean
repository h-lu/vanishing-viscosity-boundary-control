module

public import Solution.CorrectionLimit

/-! Decomposition of the exact normalized characteristic value into growth and component mismatch. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Amplitude

open Spectrum Turning Short Edge Distribution
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}


def cancel (L h : ℝ) (a : ℝ → ℝ) (E : ℝ) := Real.exp (-(BoundaryControl.A L a E/h))

variable (B : Band L a c 0)

def value (h E : ℝ) :=
  if hh : 0 < h then (B.medium hh).y (-E) L * cancel L h a E else 0

def growth (h E : ℝ) :=
  if hh : 0 < h then
    grow (potential L h a c E L) ((B.medium hh).y (-E) L) ((B.medium hh).vel (-E) L) *
      cancel L h a E else 0

def mismatch (h E : ℝ) :=
  if hh : 0 < h then
    ((B.medium hh).vel (-E) L - rootH L h a c E L * (B.medium hh).y (-E) L) *
      cancel L h a E else 0

theorem value_identity (hh : 0 < h) (hp : 0 < potential L h a c E L) :
    value B h E =
      (growth B h E - mismatch B h E/quarter L h a c E L)/(2*quarter L h a c E L) := by
  simp only [value,growth,mismatch,dite_eq_left hh,grow,position,velocity,quarter,rootH]
  have hz := Real.sqrt_pos_of_pos hp
  have hz' := Real.sqrt_pos_of_pos hz
  field_simp
  rw [Real.sq_sqrt hz.le]
  ring

theorem growth_ratio (H : Slow M L h (potential L h a c E) (D L (Q L a c h)))
    (he : 0 ≤ E) :
    Ratio ((4*M^2+16*M^3*L)*h)
      (1/quarter L h a c E 0 * Real.exp (correction L h a c E)) (growth B h E) := by
  let U := B.medium H.hh
  have ha := (H.transfer (U.flow (-E)) (U.y_zero _) (U.vel_zero _)).mul
    (show 0 ≤ cancel L h a E from (Real.exp_pos _).le)
  rw [growth,dite_eq_left H.hh,correction_eq B he H.hh H.positive]
  rw [cancel,mul_assoc (1/_) (Real.exp _) _,← Real.exp_add,← sub_eq_add_neg,← sub_div] at ha
  exact ha

theorem mismatch_bound (H : Slow M L h (potential L h a c E) (D L (Q L a c h))) :
    |mismatch B h E| ≤ cancel L h a E + M*h*value B h E := by
  let U := B.medium H.hh
  have hs (s : ℝ) (hh : |s| = 1) :=
    H.mismatch (U.flow (-E)) (U.y_zero _) (U.vel_zero _) hh
  have hc : 0 < cancel L h a E := Real.exp_pos _
  rw [mismatch,value,dite_eq_left H.hh,dite_eq_left H.hh,abs_mul,abs_of_pos hc]
  have hx : |U.vel (-E) L - rootH L h a c E L * U.y (-E) L| ≤ 1+M*h*U.y (-E) L := by
    unfold rootH
    rw [abs_le]
    constructor <;> linarith only [hs 1 (by simp),hs (-1) (by simp)]
  exact (mul_le_mul_of_nonneg_right hx hc.le).trans_eq (by ring)

end BoundaryControl.Proof.Endpoint.Amplitude
