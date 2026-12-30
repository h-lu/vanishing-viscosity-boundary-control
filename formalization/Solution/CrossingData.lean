module

public import Solution.CrossingPot

/-! Scaling of the Dirichlet solution and its energy. The incoming normalization retains the right derivative. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


structure DirichletPair (L y b h : ℝ) (q u v : ℝ → ℝ) : Prop where
  uc : ContinuousOn u (Icc y L)
  vc : ContinuousOn v (Icc y L)
  du : ∀ x ∈ Ioo y L, HasDerivAt u (v x/h) x
  dv : ∀ x ∈ Ioo y L, HasDerivAt v (q x*u x/h) x
  edge : u L = 0
  flux : v L ≠ 0
  up : ∀ x ∈ Icc b L, 0 ≤ (v L)⁻¹ * -u x
  vp : ∀ x ∈ Icc b L, 0 ≤ (v L)⁻¹ * v x

def factor (L b h : ℝ) (q : ℝ → ℝ) :=
  Real.sqrt (Real.sqrt (q L)) * Real.exp (-(∫ x in b..L, Real.sqrt (q x))/h)

def resU (L b h k : ℝ) (q u v : ℝ → ℝ) (t : ℝ) :=
  Real.sqrt (rate h k) * (factor L b h q * ((v L)⁻¹ * -u (coord b h k t)))

def resV (L b h k : ℝ) (q v : ℝ → ℝ) (t : ℝ) :=
  (factor L b h q * ((v L)⁻¹ * v (coord b h k t))) / Real.sqrt (rate h k)

namespace Crossing

variable (C : Crossing M L y b h q w)


variable (H : DirichletPair L y b h q u v)
include C H

theorem resU_deriv (ht : t ∈ Ioo (-leftLen L b h (w b)) (rightLen y b h (w b))) :
    HasDerivAt (resU L b h (w b) q u v) (resV L b h (w b) q v t) t := by
  have hd := (H.du _ (C.maps' ht)).comp t (coord_deriv _ _ _ _)
  convert (((hd.neg.const_mul ((v L)⁻¹)).const_mul (factor L b h q)).const_mul
    (Real.sqrt (rate h (w b)))) using 1 <;> try rfl
  have hh := C.hh
  have hr := Real.sqrt_pos_of_pos C.rp
  rw [resV]
  field_simp
  rw [Real.sq_sqrt C.rp.le,rate]
  have hs := C.sp
  field_simp

theorem resV_deriv (ht : t ∈ Ioo (-leftLen L b h (w b)) (rightLen y b h (w b))) :
    HasDerivAt (resV L b h (w b) q v)
      (pot b h (w b) q t*resU L b h (w b) q u v t) t := by
  have hd := (H.dv _ (C.maps' ht)).comp t (coord_deriv _ _ _ _)
  convert (((hd.const_mul ((v L)⁻¹)).const_mul (factor L b h q)).div_const
    (Real.sqrt (rate h (w b)))) using 1 <;> try rfl
  have hh := C.hh
  have hr := Real.sqrt_pos_of_pos C.rp
  have hp := C.rp
  rw [resU,pot]
  field_simp
  rw [Real.sq_sqrt C.rp.le,rate]
  have hs := C.sp
  field_simp

theorem start :
    grow (pot b h (w b) q (-leftLen L b h (w b)))
        (resU L b h (w b) q u v (-leftLen L b h (w b)))
        (resV L b h (w b) q v (-leftLen L b h (w b))) =
      Real.exp (-(∫ t in -leftLen L b h (w b)..0, Real.sqrt (pot b h (w b) q t))) := by
  have hr := C.rp
  have hp := C.high_end
  rw [C.area,grow,position,velocity,resU,resV,pot,C.left,H.edge,neg_zero,mul_zero,
    mul_zero,mul_zero,mul_zero,zero_add,inv_mul_cancel₀ H.flux,mul_one,
    Real.sqrt_div hp.le,Real.sqrt_sq hr.le,Real.sqrt_div (Real.sqrt_nonneg _),factor,neg_div]
  field_simp

omit H in
theorem before_root (ht : t ∈ Icc (-leftLen L b h (w b)) 0) :
    coord b h (w b) t ∈ Icc b L :=
  ⟨by unfold coord; linarith [mul_nonpos_of_nonneg_of_nonpos C.sp.le ht.2],
    (C.maps (Icc_subset_Icc_right C.rp'.le ht)).2⟩

omit C H in
theorem factor_nonneg : 0 ≤ factor L b h q :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

end Crossing

end BoundaryControl.Proof.Turning
