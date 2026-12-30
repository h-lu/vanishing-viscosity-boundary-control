module

public import Solution.Primitive

/-! The free Dirichlet Green operator represented by two real interval integrals. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Dirichlet


variable {L x : ℝ} {f g : Data L}

def meanPrimitive (f : Data L) : ℝ := prim (prim f) L / L
def slope (f : Data L) (x : ℝ) : ℝ := meanPrimitive f - prim f x
def solution (f : Data L) : ℝ → ℝ := prim (slope f)

theorem slope_cont (hL : 0 < L) (f : Data L) : ContinuousOn (slope f) (Icc 0 L) :=
  continuousOn_const.sub (prim_cont hL (data_int f))

theorem slope_ac (hL : 0 < L) (f : Data L) :
    AbsolutelyContinuousOnInterval (slope f) 0 L :=
  (LipschitzWith.const (meanPrimitive f)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
    (prim_ac hL (data_int f))

theorem slope_ae (hL : 0 < L) (f : Data L) :
    ∀ᵐ x ∂dx L, HasDerivAt (slope f) (-f x) x :=
  (prim_ae hL (data_int f)).mono fun _ h => h.const_sub _

theorem slope_deriv {u : ℝ → ℝ} (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (he : f =ᵐ[dx L] u) (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (slope f) (-u x) (Icc 0 L) x := by
  have hd := (prim_deriv hL hu hx).const_sub (meanPrimitive f)
  have hq (y : ℝ) (hy : y ∈ Icc 0 L) : slope f y = meanPrimitive f - prim u y := by
    rw [slope, prim_congr hy he]
  exact hd.congr hq (hq _ hx)

theorem solution_cont (hL : 0 < L) (f : Data L) : ContinuousOn (solution f) (Icc 0 L) :=
  prim_cont hL (integrable_dx (slope_cont hL f))

theorem solution_ac (hL : 0 < L) (f : Data L) :
    AbsolutelyContinuousOnInterval (solution f) 0 L :=
  prim_ac hL (integrable_dx (slope_cont hL f))

theorem solution_deriv (hL : 0 < L) (f : Data L) (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (solution f) (slope f x) (Icc 0 L) x :=
  prim_deriv hL (slope_cont hL f) hx

theorem solution_zero (f : Data L) : solution f 0 = 0 := prim_zero _

theorem solution_right (hL : 0 < L) (f : Data L) : solution f L = 0 := by
  unfold solution slope
  rw [prim_eq hL.le, integral_sub (integrable_const _)
    (integrable_dx (prim_cont hL (data_int f))), int_const_dx hL.le,
    meanPrimitive, prim_eq hL.le, mul_div_cancel₀ _ hL.ne', sub_self]

theorem slope_bound (hL : 0 < L) (f : Data L) (hx : x ∈ Icc 0 L) :
    |slope f x| ≤ 2 * (‖f‖ * Real.sqrt L) := by
  have hm : |meanPrimitive f| ≤ ‖f‖ * Real.sqrt L := by
    rw [meanPrimitive, abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm _ L]
    exact prim_bound_const (prim_cont hL (data_int f)) (fun _ => prim_bound hL f)
      (right_mem_Icc.mpr hL.le)
  exact (abs_sub _ _).trans (by linarith [prim_bound hL f hx])

theorem solution_bound (hL : 0 < L) (f : Data L) (hx : x ∈ Icc 0 L) :
    |solution f x| ≤ x * (2 * (‖f‖ * Real.sqrt L)) :=
  prim_bound_const (slope_cont hL f) (fun _ => slope_bound hL f) hx

theorem slope_add (hL : 0 < L) (f g : Data L) (hx : x ∈ Icc 0 L) :
    slope (f+g) x = slope f x + slope g x := by
  have he (y : ℝ) (hy : y ∈ Icc 0 L) : prim (f+g : Data L) y = prim f y + prim g y := by
    rw [prim_congr hy (Lp.coeFn_add f g), prim_add hy (data_int f) (data_int g)]
  have he' : prim (f+g : Data L) =ᵐ[dx L] prim f + prim g := (ae_Icc L).mono he
  have hl := right_mem_Icc.mpr hL.le
  unfold slope meanPrimitive
  rw [he x hx, prim_congr hl he', prim_add hl (integrable_dx (prim_cont hL (data_int f)))
    (integrable_dx (prim_cont hL (data_int g)))]
  ring

theorem slope_mul (hL : 0 < L) (s : ℝ) (f : Data L) (hx : x ∈ Icc 0 L) :
    slope (s • f) x = s * slope f x := by
  have he (y : ℝ) (hy : y ∈ Icc 0 L) : prim (s • f : Data L) y = s * prim f y := by
    rw [prim_congr hy (Lp.coeFn_smul s f), prim_mul hy.1]
  have he' : prim (s • f : Data L) =ᵐ[dx L] s • prim f := (ae_Icc L).mono he
  unfold slope meanPrimitive
  rw [he x hx, prim_congr (right_mem_Icc.mpr hL.le) he', prim_mul hL.le]
  ring

theorem solution_add (hL : 0 < L) (f g : Data L) (hx : x ∈ Icc 0 L) :
    solution (f+g) x = solution f x + solution g x := by
  have he : slope (f+g) =ᵐ[dx L] slope f + slope g :=
    (ae_Icc L).mono fun _ hy => slope_add hL f g hy
  unfold solution
  rw [prim_congr hx he, prim_add hx (integrable_dx (slope_cont hL f))
    (integrable_dx (slope_cont hL g))]

theorem solution_mul (hL : 0 < L) (s : ℝ) (f : Data L) (hx : x ∈ Icc 0 L) :
    solution (s • f) x = s * solution f x := by
  have he : slope (s • f) =ᵐ[dx L] s • slope f :=
    (ae_Icc L).mono fun _ hy => slope_mul hL s f hy
  unfold solution
  rw [prim_congr hx he, prim_mul hx.1]

theorem energy_identity (hL : 0 < L) (f g : Data L) :
    (∫ x, solution f x * g x ∂dx L) = ∫ x, slope f x * slope g x ∂dx L := by
  have hp := (solution_ac hL f).integral_mul_deriv_eq_deriv_mul (slope_ac hL g)
  rw [solution_right hL, solution_zero, zero_mul, zero_mul, sub_zero, zero_sub,
    ← integral_dx hL.le, ← integral_dx hL.le] at hp
  have he : (∫ x, solution f x * deriv (slope g) x ∂dx L) =
      -(∫ x, solution f x * g x ∂dx L) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [slope_ae hL g] with x hx
    rw [hx.deriv, mul_neg]
  rw [he, neg_inj] at hp
  refine hp.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_Ioo L] with x hx
  rw [((solution_deriv hL f (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv]

theorem solution_injective (hL : 0 < L) (f : Data L)
    (he : solution f =ᵐ[dx L] (fun _ => 0)) : f = 0 := by
  have hs : EqOn (solution f) (fun _ => 0) (Icc 0 L) := by
    apply Measure.eqOn_Icc_of_ae_eq volume hL.ne _ (solution_cont hL f) continuousOn_const
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact he
  have hd : EqOn (slope f) (fun _ => 0) (Icc 0 L) := by
    intro x hx
    have hz : HasDerivWithinAt (solution f) 0 (Icc 0 L) x :=
      (hasDerivWithinAt_const x (Icc 0 L) (0 : ℝ)).congr (fun _ h => hs h) (hs hx)
    exact ((solution_deriv hL f hx).derivWithin (uniqueDiffOn_Icc hL x hx)).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc hL x hx))
  apply Lp.ext
  filter_upwards [slope_ae hL f, ae_Ioo L, Lp.coeFn_zero ℝ 2 (dx L)] with x hx hi hz
  have hd' : slope f =ᶠ[𝓝 x] (fun _ => 0) :=
    by filter_upwards [Icc_mem_nhds hi.1 hi.2] with u ht; exact hd ht
  have hu := hx.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hd')
  rw [hz, neg_eq_zero.mp hu]
  rfl

end BoundaryControl.Proof.Dirichlet
