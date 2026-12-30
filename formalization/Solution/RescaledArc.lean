module

public import Solution.JointCritical

/-! The finite reflection formula on a dilated contour, still at the actual normalized Dirichlet levels. -/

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

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}

variable {f : ℂ → ℂ} {modes : Modes L a c h}


theorem scale_arc (hd : 0 < d) (f : ℂ → ℂ) (u : ℂ) (R : ℝ) :
    arc d u 0 (d*R) f = ∫ v in (0:ℝ)..R, u*((d:ℂ)*f (d*route u v)) := by
  calc
    _ = (d:ℂ)*∫ v in (0:ℝ)..R, u*f (path d u (d*v)) := by
      rw [intervalIntegral.integral_comp_mul_left (fun t => u*f (path d u t)) hd.ne',
        mul_zero,Complex.real_smul,Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd.ne')]
      rfl
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [mul_left_comm,show path d u (d*t) = d*route u t by unfold route path; push_cast; ring]

theorem leg_rep (H : Gapped L a c h) (hd : 0 < d)
    (he : ∀ i : Level L a c h, d < i.energy) (hb : Envelope F C r) (hX : 0 ≤ X)
    (hf : ∀ {v z}, Ray 1 v z → F X z =
      f (d*z) * (blaschke S Level.energy (d*z))⁻¹)
    (b : Level L a c h → ℝ) (hu : Direction u) :
    Tendsto (fun R => arc d u 0 (d*R) (fun z => f z * cauchy S Level.energy b z))
      atTop (𝓝 (leg F (reflectPacket S Level.energy d b) X u)) := by
  let g := reflectPacket S Level.energy d b
  apply (intervalIntegral_tendsto_integral_Ioi (μ := volume) 0
    (hb.beam_int g hX hu) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [scale_arc hd]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [id_eq,uIcc_of_le hR] at hv
  have hz := hu.ray hv.1
  have he' := ray_scale hd hz
  have hl := lap_reflect (S := S) H.positive (energy_injective _ _ _ _) hd
    he'.re_pos (fun i _ => he'.ne (he i)) b
  rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')] at hl
  dsimp only [beam,g]
  rw [hf hz,mul_assoc,← hl]
  ring

theorem readout_rep (H : Gapped L a c h) (hd : 0 < d)
    (he : ∀ i : Level L a c h, d < i.energy) (hb : Envelope F C r) (hX : 0 ≤ X)
    (hf : ∀ {v z}, Ray 1 v z → F X z =
      f (d*z) * (blaschke S Level.energy (d*z))⁻¹)
    (b : Level L a c h → ℝ) (hdec : Decays f) :
    readout F (reflectPacket S Level.energy d b) X =
      ∑ i ∈ S, (b i:ℂ) * f i.energy := by
  have h₁ := (wing_sum hdec hd (S := S) (fun i _ => he i) b).comp (tendsto_id.const_mul_atTop hd)
  have h₂ := (leg_rep H hd he hb hX hf b up).sub (leg_rep H hd he hb hX hf b down)
  have ht := tendsto_nhds_unique h₂ h₁
  rw [readout,ht,mul_div_cancel_left₀ _ (norm_pos_iff.mp (by rw [residue_norm]; positivity))]

end BoundaryControl.Proof.Critical
