module

public import Solution.SpatialLimit

/-! The two scaled kernels have a common integrable envelope in the contour and output variables. -/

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

variable {q : ℝ} {k : ℂ}


def Dominated (F : ℝ → ℂ → ℂ) (C r : ℝ) : Prop :=
  ∀ {X v z}, 0 ≤ X → Ray 1 v z → ‖F X z‖ ≤ C * Real.exp (-r*X) * Real.exp (-v)

def model (X : ℝ) (z : ℂ) := airy z*damp X z

namespace Scaling
variable (D : Scaling L a c)


theorem site_decay (hh : 0 < h) (hp : Positive L a) (hR : 0 < R)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ R)
    (hd : D.vertex h ≤ m L a) (hz : Ray 1 v z) (X : ℝ) :
    ‖D.boundary h X z‖ ≤ a 0*D.B.pref*Real.exp (-(a 0/(120*R))*X) *
      surcharge L a h (D.vertex h) v := by
  have h₀ := hp _ (left_mem_Icc.mpr D.B.hL.le)
  have hpr := D.B.pref_pos
  unfold boundary
  dsimp only
  split_ifs with hx
  · have hu := D.B.Y_gauged hp hh (ray_scale (D.vp hh) hz) hd hr hx
    rw [norm_mul,Complex.norm_of_nonneg h₀.le,norm_mul,Complex.norm_of_nonneg
      (show 0 ≤ gauge a h _ from (Real.exp_pos _).le),fixedY,dite_eq_left (D.B.medium hh)]
    apply (mul_le_mul_of_nonneg_left hu h₀.le).trans_eq
    rw [surcharge,add_div,Real.exp_add,show -D.site (a 0*X) h*D.vertex h/(120*R)/h =
      -(a 0/(120*R))*X by
        rw [site,neg_mul,mul_assoc _ (D.width h),D.wh hh]
        field_simp]
    ring
  rw [norm_zero]
  unfold surcharge
  positivity

theorem joint_domination (hp : Positive L a) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ᶠ p in D.regime,
      Dominated (D.timeKernel p) C r ∧ Dominated (D.spaceKernel p) C r := by
  obtain ⟨R,hR,hr⟩ := exists_p_bound D.B.ha.continuousOn
  obtain ⟨M,hM⟩ := D.charged
  have h₀ := hp _ (left_mem_Icc.mpr D.B.hL.le)
  let r := min 1 (a 0/(120*R))
  let C := max 1 (a 0*D.B.pref)
  have hc : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C*Real.exp M,r,by positivity,lt_min one_pos (by positivity),min_le_left _ _,?_⟩
  filter_upwards [D.visc.eventually hM,D.visc.eventually (D.vz.eventually_le_const D.B.m_pos),D.gap]
    with p hg hd hp'
  have hh := hp'.some.hh
  constructor
  · intro X v z hX hz
    have he := (le_mul_of_one_le_right (norm_nonneg _) (surcharge_ge D.B hh
      (D.vp hh) hz.hy)).trans (hg p.set hz)
    rw [timeKernel,norm_mul,damp_norm]
    have hb : -z.re*X ≤ -r*X := mul_le_mul_of_nonneg_right
      (neg_le_neg ((min_le_left _ _).trans (by rw [hz.re]; linarith [hz.hy]))) hX
    apply (mul_le_mul he (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le (Real.exp_pos _).le).trans
    rw [sub_eq_add_neg,Real.exp_add]
    exact (le_mul_of_one_le_left (by positivity) (show 1 ≤ C from le_max_left _ _)).trans_eq (by ring)
  intro X v z hX hz
  have hd' := D.site_decay hh hp hR hr hd hz X
  have hb : -(a 0/(120*R))*X ≤ -r*X := mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right _ _)) hX
  rw [spaceKernel,norm_mul]
  apply (mul_le_mul_of_nonneg_left hd' (norm_nonneg _)).trans
  rw [← mul_assoc,mul_right_comm]
  have he := mul_le_mul (hg p.set hz) (mul_le_mul (show a 0 * D.B.pref ≤ C from le_max_right _ _)
    (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le hc.le)
    (mul_nonneg (mul_pos h₀ D.B.pref_pos).le (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [sub_eq_add_neg,Real.exp_add] at he
  exact he.trans_eq (by ring)

end Scaling

end BoundaryControl.Proof.Critical
