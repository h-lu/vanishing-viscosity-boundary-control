module

public import Solution.RescaledArc

/-! The reflected input at scale d and the two pointwise identities for a finite packet at the critical time. -/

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


theorem const_decay (hf : Decays f) (b : ℂ) : Decays (fun z => b*f z) := by
  obtain ⟨C,r,hr,hg⟩ := hf.decay
  refine ⟨hf.entire.const_mul _,‖b‖+C,r,hr,fun z hz => ?_⟩
  rw [norm_mul,add_sub_assoc,Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp ‖b‖]) (hg z hz) (norm_nonneg _) (Real.exp_pos _).le

namespace Scaling
variable (D : Scaling L a c)


def input (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) :=
  reflectPacket S Level.energy (D.vertex h) b

structure Frame (S : Finset (Level L a c h)) : Prop where
  hp : Positive L a
  hh : 0 < h
  high : ∀ i : Level L a c h, D.vertex h < i.energy
  gap : Nonempty (Gapped L a c h)
  dom : ∃ C r, Envelope (D.timeKernel ⟨h,S⟩) C r ∧ Envelope (D.spaceKernel ⟨h,S⟩) C r

theorem frames (hp : Positive L a) : ∀ᶠ p in stages L a c, D.Frame p.set := by
  obtain ⟨C,r,h₁,h₂⟩ := D.joint hp
  filter_upwards [staged D.B,stage_h.eventually (D.vz.eventually_lt_const D.B.gap_pos),
    h₁.bounds.filter_mono D.finer,h₂.bounds.filter_mono D.finer] with p hg he hu hv
  exact ⟨hp,hg.some.hh,fun i => he.trans_le (hg.some.energy i),hg,C,r,hu,hv⟩

namespace Frame
variable {D : Scaling L a c} (H : D.Frame S)
include H

theorem ht : 0 < tauReal L a := tauReal_pos D.B.hL D.B.ha.continuousOn (.inl H.hp)
theorem h₀ : 0 < a 0 := H.hp _ (left_mem_Icc.mpr D.B.hL.le)

theorem time_value (hg : Groups modes S b) (hX : 0 ≤ X) :
    readout (D.timeKernel ⟨h,S⟩) (D.input S b) X =
    (modes.out (tauReal L a + D.width h * X):ℂ) := by
  obtain ⟨C,r,hu,_⟩ := H.dom
  rw [hg.out_eq]
  apply readout_rep H.gap.some (D.vp H.hh) H.high hu hX _
    b (damp_decays (div_pos (add_pos_of_pos_of_nonneg H.ht
      (mul_nonneg (D.wp H.hh).le hX)) H.hh))
  intro v z _
  change pivotTerm S (D.vertex h) z * damp X z = _
  rw [pivotTerm,mul_right_comm]
  congr 1
  rw [damp,damp,damp,← Complex.exp_add]
  congr 1
  have := Complex.ofReal_ne_zero.mpr H.hh.ne'
  have he : (D.width h:ℂ)*D.vertex h = h := by exact_mod_cast D.wh H.hh
  push_cast
  field_simp
  linear_combination X*z*he

theorem space_at (hg : Groups modes S b) (hX : 0 ≤ X)
    (hx : D.site (a 0*X) h ∈ Icc 0 L) :
    readout (D.spaceKernel ⟨h,S⟩) (D.input S b) X =
    (a 0:ℂ) * modes.state (tauReal L a) (D.site (a 0*X) h) := by
  let x := D.site (a 0*X) h
  let H' := H.gap.some.H
  let f := fun z => ((a 0:ℂ) * gauge a h x) * (damp (tauReal L a/h) z * H'.Y z x)
  have hf : Decays f := const_decay (damp_growth (div_pos H.ht H.hh) (H'.Y_entire x)
    (fun _ hε => by obtain ⟨C,hC⟩ := H'.growth hε; exact ⟨C,fun z => hC _ x hx⟩)) _
  obtain ⟨C,r,_,hu⟩ := H.dom
  rw [input,readout_rep H.gap.some (D.vp H.hh) H.high hu hX _ b hf,hg.state_eq H' _ hx,
    Finset.mul_sum,Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => by unfold f x gauge; ring
  intro v z _
  change pivotTerm S (D.vertex h) z * D.boundary h X z = _
  simp only [boundary,ite_eq_left hx,fixedY,dite_eq_left H',pivotTerm,f,x]
  ring

end Frame

end Scaling

end BoundaryControl.Proof.Critical
