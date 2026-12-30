module

public import Solution.RayGrowth
public import Solution.Reflection

/-! Rational identities for reflection in a finite family of distinct real exponentials. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {w : ι → ℝ} {i j : ι} {z : ℂ}


def ratio (t : ℝ) (z : ℂ) := ((t:ℂ)-z)/(t+z)

def blaschke (S : Finset ι) (w : ι → ℝ) (z : ℂ) := ∏ j ∈ S, ratio (w j) z

def pivot (S : Finset ι) (w : ι → ℝ) (j : ι) := product (S.erase j) w (w j)

def entry (S : Finset ι) (w : ι → ℝ) (i j : ι) :=
  2*w j / ((w i+w j) * pivot S w j)

omit [DecidableEq ι] in
theorem blaschke_real (S : Finset ι) (w : ι → ℝ) (t : ℝ) :
    blaschke S w t = (product S w t : ℂ) := by
  simp [blaschke,product,ratio,factor,Complex.ofReal_prod]

omit [DecidableEq ι] in
theorem blaschke_neg (S : Finset ι) (w : ι → ℝ) (t : ℝ) :
    blaschke S w (-↑t) = (product S w t : ℂ)⁻¹ := by
  simp [blaschke,product,ratio,factor,Complex.ofReal_prod,sub_eq_add_neg]

theorem pivot_ne (S : Finset ι) (hw : ∀ i, 0 < w i) (hi : Function.Injective w) (j : ι) :
    pivot S w j ≠ 0 := product_ne hw hi (Finset.notMem_erase j S)

theorem entry_insert {a : ι} (ha : a ∉ S) (hj : j ∈ S) (i : ι) :
    (entry (insert a S) w i j:ℂ) = entry S w i j * (↑(w a)+↑(w j)) / (↑(w a)-↑(w j)) := by
  have hn : a ∉ S.erase j := fun h => ha (Finset.mem_of_mem_erase h)
  have hne : a ≠ j := fun h => ha (h.symm ▸ hj)
  unfold entry pivot product
  rw [Finset.erase_insert_of_ne hne,Finset.prod_insert hn]
  simp only [factor,div_eq_mul_inv,mul_inv_rev,inv_inv,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_add,Complex.ofReal_sub]
  ring

private theorem entry_new {a : ι} (hw : ∀ i, 0 < w i) (ha : a ∉ S) (hi : i ∈ S) :
    (entry (insert a S) w i a:ℂ) =
      2*↑(w a) * (blaschke (S.erase i) w (-↑(w a)) / ((w i:ℂ) + -↑(w a))) := by
  rw [blaschke_neg,entry,pivot,Finset.erase_insert ha]
  have hp : product S w (w a) = factor (w i) (w a) * product (S.erase i) w (w a) :=
    (S.mul_prod_erase (fun j => factor (w j) (w a)) hi).symm
  rw [hp]
  rw [factor,← mul_assoc (w i+w a),mul_div_cancel₀ _ (add_pos (hw i) (hw a)).ne']
  simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_ofNat,← sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,mul_assoc]

private theorem split_term {u v c : ℂ} (hu : u+z ≠ 0) (hv : v+z ≠ 0) (hn : u-v ≠ 0) :
    ((u-z)/(u+z)) * (c/(v+z)) =
      (2*u)*(c/(v+ -u))/(u+z) + c*(u+v)/(u-v)/(v+z) := by
  rw [show v+ -u = -(u-v) by ring,div_neg]
  field_simp
  ring


private theorem expansion_aux (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hi : i ∉ S) (hz : ∀ j ∈ insert i S, (w j:ℂ)+z ≠ 0) :
    blaschke S w z / ((w i:ℂ)+z) =
      ∑ j ∈ insert i S, (entry (insert i S) w i j:ℂ) / ((w j:ℂ)+z) := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have he : entry {i} w i i = 1 := by
      simp [entry,pivot,product,← two_mul,(hw i).ne']
    simp [blaschke,he]
  | @insert a S ha ih =>
    have hi' : i ≠ a ∧ i ∉ S := by simpa only [Finset.mem_insert, not_or] using hi
    rw [Finset.insert_comm] at hz ⊢
    have hn : a ∉ insert i S := by simp [hi'.1.symm,ha]
    have hne (j : ι) (hj : j ∈ insert i S) : (w a:ℂ) - ↑(w j) ≠ 0 :=
      sub_ne_zero.mpr fun e => hn (hwi (Complex.ofReal_injective e) ▸ hj)
    have hiS := Finset.mem_insert_self i S
    have hh (j : ι) (hj : j ∈ insert i S) := hz j (Finset.mem_insert_of_mem hj)
    have hb : blaschke (insert a S) w z = ratio (w a) z * blaschke S w z :=
      Finset.prod_insert ha
    rw [hb,mul_div_assoc,ih hi'.2 hh,Finset.sum_insert hn,entry_new hw hn hiS,
      Finset.erase_insert hi'.2,ih hi'.2 (fun j hj => by
        rw [show (w j:ℂ) + -↑(w a) = -((w a:ℂ)-↑(w j)) by ring]
        exact neg_ne_zero.mpr (hne j hj)),Finset.mul_sum,Finset.mul_sum,Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [entry_insert hn hj,ratio]
    exact split_term (hz _ (Finset.mem_insert_self _ _)) (hh _ hj) (hne j hj)

theorem fraction (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hi : i ∈ S) (hz : ∀ j ∈ S, (w j:ℂ)+z ≠ 0) :
    blaschke (S.erase i) w z / ((w i:ℂ)+z) =
      ∑ j ∈ S, (entry S w i j:ℂ) / ((w j:ℂ)+z) := by
  simpa only [Finset.insert_erase hi] using
    expansion_aux hw hwi (Finset.notMem_erase i S) (z := z) (by rwa [Finset.insert_erase hi])

end BoundaryControl.Proof.HalfLine
