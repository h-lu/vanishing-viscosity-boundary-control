module

public import Solution.CrossingData

/-! Exact connection between the layer action, allowed stress and weighted terminal flux. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}

namespace Crossing

variable (C : Crossing M L y b h q w)

include C


variable (H : DirichletPair L y b h q u v)
include H

def layer (C : Crossing M L y b h q w) (H : DirichletPair L y b h q u v) : Layer M where
  l := leftLen L b h (w b)
  r := rightLen y b h (w b)
  q := pot b h (w b) q
  w := grad b h (w b) w
  u := resU L b h (w b) q u v
  v := resV L b h (w b) q v
  one := C.one
  lp := C.lp
  rp := C.rp'
  qc := (C.qc.comp (coord_cont _ _ _).continuousOn C.maps).div_const _
  wc := (C.wc.comp (coord_cont _ _ _).continuousOn C.maps).neg.div_const _
  uc := continuousOn_const.mul (continuousOn_const.mul
    (continuousOn_const.mul (H.uc.comp (coord_cont _ _ _).continuousOn C.maps).neg))
  vc := (continuousOn_const.mul (continuousOn_const.mul
    (H.vc.comp (coord_cont _ _ _).continuousOn C.maps))).div_const _
  dq _ ht := C.pot_deriv ht
  dw _ ht := C.grad_deriv ht
  du _ ht := C.resU_deriv H ht
  dv _ ht := C.resV_deriv H ht
  center := by simp [pot,coord,C.zero]
  slope := by simp [grad,coord,C.slope.ne']
  low _ ht := C.pot_low ht
  high _ ht := C.grad_bound ht
  sign _ ht := C.pot_sign ht
  up _ ht := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg factor_nonneg (H.up _ (C.before_root ht)))
  vp _ ht := div_nonneg (mul_nonneg factor_nonneg (H.vp _ (C.before_root ht)))
    (Real.sqrt_nonneg _)
  initial := C.start H

theorem identity :
    (C.layer H).output *
      (v L^2 * Real.exp (2*(∫ x in b..L, Real.sqrt (q x))/h)) =
    (v y^2+(-q y)*u y^2) * (Real.sqrt (q L)/Real.sqrt (-q y)) := by
  change action (-pot b h (w b) q (rightLen y b h (w b)))
    (resU L b h (w b) q u v (rightLen y b h (w b)))
    (resV L b h (w b) q v (rightLen y b h (w b)))*_ = _
  have he : factor L b h q ^ 2 * Real.exp (2*(∫ x in b..L, Real.sqrt (q x))/h) =
      Real.sqrt (q L) := by
    rw [factor,mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _),mul_assoc,sq (Real.exp _),
      ← Real.exp_add,← Real.exp_add,show ∀ x : ℝ, -x/h+-x/h+2*x/h = 0 from fun x => by ring,
      Real.exp_zero,mul_one]
  have hr := C.rp
  have hs := C.low_end
  have hv := H.flux
  rw [action,pot,resU,resV,C.right,← neg_div,Real.sqrt_div hs.le,Real.sqrt_sq hr.le,
    div_pow,Real.sq_sqrt hr.le,mul_pow (Real.sqrt _),Real.sq_sqrt hr.le]
  rw [← he]
  field_simp

end Crossing

theorem connection_uniform (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ {L y b h : ℝ} {q w u v : ℝ → ℝ} (C : Crossing M L y b h q w)
      (H : DirichletPair L y b h q u v),
      R^3*h^2 ≤ (L-b)^3*w b → R^3*h^2 ≤ (b-y)^3*w b →
      |(C.layer H).output-K| < ε := by
  obtain ⟨K,hK,ht⟩ := connection M
  refine ⟨K,hK,fun ε he => ?_⟩
  obtain ⟨R,hR⟩ := layers_iff.mp (Metric.tendsto_nhds.mp ht ε he)
  refine ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro L y b h q w u v C H h₁ h₂
  have hh (x : ℝ) (hx : 0 < x) (hl : (max 1 R)^3*h^2 ≤ x^3*w b) :
      R ≤ x/scale h (w b) := by
    apply (le_max_right _ _).trans
    rw [le_div_iff₀ C.sp]
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hx.le
    rw [mul_pow,C.scale_cube,mul_div_assoc',div_le_iff₀ C.slope]
    exact hl
  rw [← Real.dist_eq]
  exact hR _ (hh _ (sub_pos.mpr C.rb) h₁) (hh _ (sub_pos.mpr C.lb) h₂)

end BoundaryControl.Proof.Turning
