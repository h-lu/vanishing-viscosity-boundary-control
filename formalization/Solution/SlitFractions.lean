module

public import Solution.SlitProbe

/-! Partial fractions of the inverse Blaschke product including its constant term at infinity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


open scoped Classical

def inverse (S : Finset ι) (w : ι → ℝ) (s : ℝ) := ∏ i ∈ S, ((w i+s)/(w i-s))
def mass (S : Finset ι) (w : ι → ℝ) (i : ι) := 2*w i/pivot S w i

theorem inverse_eq (S : Finset ι) (w : ι → ℝ) (s : ℝ) :
    inverse S w s = (product S w s)⁻¹ := by
  simp [inverse,product,factor]

theorem mass_insert (hi : i ∉ S) (hj : j ∈ S) :
    mass (insert i S) w j = (w i+w j)/(w i-w j)*mass S w j := by
  have hn : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [mass,mass,pivot,Finset.erase_insert_of_ne hne,product,Finset.prod_insert hn,
    factor,pivot,product]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem split_residue {c : ℝ} (hu : u ≠ s) (hv : v ≠ s) (h : u ≠ v) :
    (u+s)/(u-s) * (c/(v-s)) =
      2*u/(u-s) * (c/(v-u)) + ((u+v)/(u-v)*c)/(v-s) := by
  have := sub_ne_zero.mpr hu
  have := sub_ne_zero.mpr hv
  have := sub_ne_zero.mpr h
  rw [← neg_sub u v,div_neg]
  field_simp
  ring

theorem inverse_expand (hwi : Function.Injective w) (hs : ∀ i ∈ S, w i ≠ s) :
    inverse S w s = (-1:ℝ)^S.card + ∑ i ∈ S, mass S w i/(w i-s) := by
  induction S using Finset.induction_on generalizing s with
  | empty => simp [inverse]
  | @insert i S hi ih =>
    have hn (j : ι) (hj : j ∈ S) : w j ≠ w i := fun e => hi (hwi e ▸ hj)
    have hu := hs i (Finset.mem_insert_self _ _)
    have hv (j : ι) (hj : j ∈ S) := hs j (Finset.mem_insert_of_mem hj)
    have he : mass (insert i S) w i = 2*w i * inverse S w (w i) := by
      rw [mass,pivot,Finset.erase_insert hi,inverse_eq,div_eq_mul_inv]
    have hi' : inverse (insert i S) w s = (w i+s)/(w i-s) * inverse S w s :=
      Finset.prod_insert hi
    have hr : (w i+s)/(w i-s) = 2*w i/(w i-s) - 1 := by
      have := sub_ne_zero.mpr hu
      field_simp
      ring
    rw [hi',ih hv,Finset.card_insert_of_notMem hi,Finset.sum_insert hi,he,ih hn,
      mul_div_right_comm, mul_add,Finset.mul_sum, mul_add,Finset.mul_sum]
    have hsum :
        (∑ j ∈ S, (w i+s)/(w i-s)*(mass S w j/(w j-s))) =
        (∑ j ∈ S, 2*w i/(w i-s)*(mass S w j/(w j-w i))) +
        (∑ j ∈ S, mass (insert i S) w j/(w j-s)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => by
        rw [mass_insert hi hj]
        exact split_residue hu (hv j hj) (hn j hj).symm
    rw [hsum,hr,pow_succ]
    ring

end BoundaryControl.Proof.Short
