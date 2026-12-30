module

public import Solution.CubicMoment

/-! A countably generated filter controlling both the linear and cubic terms in the critical scaling. -/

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


namespace Scaling
variable (D : Scaling L a c)


def vertex (h : ℝ) := (h/D.A)^((↑(3:ℕ):ℝ)⁻¹)
def width (h : ℝ) := D.A * D.vertex h ^ 2

theorem vp (hh : 0 < h) : 0 < D.vertex h := Real.rpow_pos_of_pos (div_pos hh D.pos) _

theorem wp (hh : 0 < h) : 0 < D.width h := mul_pos D.pos (sq_pos_of_pos (D.vp hh))

theorem vh (hh : 0 < h) : D.A * D.vertex h ^ 3 = h := by
  rw [vertex,Real.rpow_inv_natCast_pow (div_pos hh D.pos).le (by decide),
    mul_div_cancel₀ _ D.pos.ne']

theorem wh (hh : 0 < h) : D.width h * D.vertex h = h := by
  rw [width,mul_assoc,← pow_succ,D.vh hh]

theorem vz : Tendsto D.vertex (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : Continuous D.vertex := (continuous_id.div_const _).rpow_const (fun _ => .inr (by positivity))
  simpa only [vertex,zero_div,Real.zero_rpow (by norm_num : (↑(3:ℕ):ℝ)⁻¹ ≠ 0)] using
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

theorem wz : Tendsto D.width (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using! (D.vz.pow 2).const_mul D.A

def enough (p : Stage L a c) :=
  trace L a 0 - p.h*D.B.A ≤ weight p.set 0 ∧
    weight p.set 0 ≤ (1+p.h*D.B.C)*trace L a 0

def regime : Filter (Stage L a c) :=
  comap Stage.h (𝓝[>] (0:ℝ)) ⊓ comap (fun p => third p.set) (𝓝 (3*D.A/8)) ⊓ 𝓟 {p | D.enough p}

instance : IsCountablyGenerated D.regime := by unfold regime; infer_instance

theorem finer : stages L a c ≤ D.regime := by
  refine le_inf (le_inf stage_h.le_comap D.cubic.le_comap)
    (le_principal_iff.mpr (stages_iff.mpr ?_))
  filter_upwards [D.B.weight_estimates] with h hw
  exact (hw 0 le_rfl).2.mono fun S hs => ⟨hs,(hw 0 le_rfl).1 S⟩

instance : NeBot D.regime := neBot_of_le D.finer

theorem visc : Tendsto Stage.h D.regime (𝓝[>] (0:ℝ)) :=
  tendsto_comap.mono_left (inf_le_left.trans inf_le_left)

theorem viscosity : Tendsto Stage.h D.regime (𝓝 0) := D.visc.mono_right nhdsWithin_le_nhds

theorem cube : Tendsto (fun p => third p.set) D.regime (𝓝 (3*D.A/8)) :=
  tendsto_comap.mono_left (inf_le_left.trans inf_le_right)

theorem sufficient : ∀ᶠ p in D.regime, D.enough p :=
  le_principal_iff.mp (show D.regime ≤ 𝓟 {p | D.enough p} from inf_le_right)

theorem gap : ∀ᶠ p in D.regime, Nonempty (Gapped L a c p.h) :=
  D.visc.eventually (gapped_eventually D.B)

theorem first : Tendsto (fun p => weight p.set 0) D.regime (𝓝 (trace L a 0)) := by
  have hu := ((D.viscosity.mul_const D.B.C).const_add 1).mul_const (trace L a 0)
  have hl := (tendsto_const_nhds (x := trace L a 0)).sub (D.viscosity.mul_const D.B.A)
  simp only [zero_mul,add_zero,one_mul,sub_zero] at hu hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (D.sufficient.mono fun _ h => h.1) (D.sufficient.mono fun _ h => h.2)

theorem linear : Tendsto (fun p => D.vertex p.h * ((2*weight p.set 0 - tauReal L a)/p.h))
    D.regime (𝓝 0) := by
  have hu := (D.vz.comp D.visc).mul_const (2*D.B.C*trace L a 0)
  have hl := (D.vz.comp D.visc).mul_const (-(2*D.B.A))
  rw [zero_mul] at hu hl
  rw [← trace_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [D.gap,D.sufficient] with p h h'
    apply mul_le_mul_of_nonneg_left _ (D.vp h.some.hh).le
    rw [le_div_iff₀ h.some.hh]
    linarith only [h'.1]
  filter_upwards [D.gap,D.sufficient] with p h h'
  apply mul_le_mul_of_nonneg_left _ (D.vp h.some.hh).le
  rw [div_le_iff₀ h.some.hh]
  linarith only [h'.2]

end Scaling

end BoundaryControl.Proof.Critical
