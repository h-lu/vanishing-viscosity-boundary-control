module

public import Solution.Balance

/-! Clearing the two finite denominators in the symmetric exponential multiplier. -/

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

def den (S : Finset ι) (w : ι → ℝ) (z : ℂ) := ∏ i ∈ S, ((w i:ℂ)-z)

def num (S : Finset ι) (w b : ι → ℝ) (h : ℝ) (z : ℂ) :=
  den S w z + h * ∑ i ∈ S, (b i:ℂ) * den (S.erase i) w z

def rational (S : Finset ι) (w b : ι → ℝ) (h : ℝ) (z : ℂ) :=
  1 + (h:ℂ) * HalfLine.cauchy S w b z

def symmetric (S : Finset ι) (w b : ι → ℝ) (h T : ℝ) (z : ℂ) :=
  Complex.exp ((T/(2*h):ℝ)*z) * num S w b h z +
  Complex.exp ((T/(2*h):ℝ)*(-z)) * num S w b h (-z)

theorem den_entire (S : Finset ι) (w : ι → ℝ) : Differentiable ℂ (den S w) :=
  Differentiable.fun_finsetProd (f := fun i z => (w i:ℂ)-z) fun _ _ => by fun_prop

theorem den_ne (hw : ∀ i ∈ S, (w i:ℂ) ≠ z) : den S w z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hw i hi)

theorem den_at (hi : i ∈ S) : den S w (w i) = 0 :=
  Finset.prod_eq_zero hi (sub_self _)

theorem den_erase (hi : i ∈ S) (w : ι → ℝ) (z : ℂ) :
    den S w z = ((w i:ℂ)-z)*den (S.erase i) w z :=
  (Finset.mul_prod_erase S (fun j => (w j:ℂ)-z) hi).symm

theorem quotient (S : Finset ι) (w : ι → ℝ) (z : ℂ) :
    blaschke S w z = den S w z / den S w (-z) := by
  simp only [blaschke,ratio,den,sub_neg_eq_add,Finset.prod_div_distrib]

theorem num_of_ne (hn : ∀ i ∈ S, (w i:ℂ) ≠ z) :
    num S w b h z = rational S w b h z * den S w z := by
  rw [num,rational,add_mul,one_mul,mul_assoc,HalfLine.cauchy,Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [den_erase hi]
  have hp := sub_ne_zero.mpr (hn i hi)
  field_simp

theorem num_at (hi : i ∈ S) :
    num S w b h (w i) = h * ((b i:ℂ)*den (S.erase i) w (w i)) := by
  rw [num,den_at hi,zero_add,Finset.sum_eq_single_of_mem i hi]
  intro j _ hj
  rw [den_at (Finset.mem_erase.mpr ⟨hj.symm,hi⟩),mul_zero]

theorem num_entire (S : Finset ι) (w b : ι → ℝ) (h : ℝ) :
    Differentiable ℂ (num S w b h) := by
  have h₁ := den_entire S w
  have h₂ (i : ι) := den_entire (S.erase i) w
  unfold num
  fun_prop

theorem symmetric_entire (S : Finset ι) (w b : ι → ℝ) (h T : ℝ) :
    Differentiable ℂ (symmetric S w b h T) := by
  have := num_entire S w b h
  unfold symmetric
  fun_prop

theorem symmetric_even (S : Finset ι) (w b : ι → ℝ) (h T : ℝ) (z : ℂ) :
    symmetric S w b h T (-z) = symmetric S w b h T z := by
  rw [symmetric,neg_neg,add_comm]
  rfl

theorem rational_neg (hw : ∀ i, 0 < w i) (hh : 0 < h) (i : ι) :
    rational S w b h (-↑(w i)) =
      ↑(1 + inner ℝ (packet S w h b) (kernel (w i/h))) := by
  rw [rational,HalfLine.cauchy,packet,sum_inner,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_sum,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [real_inner_smul_left,gram_scaled hw hh,sub_neg_eq_add]
    push_cast
    ring

theorem reflect_at (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hh : 0 < h)
    (hi : i ∈ S) :
    (↑(inner ℝ (reflectPacket S w h b) (kernel (w i/h))) : ℂ) * den S w (-↑(w i)) =
      num S w b h (w i) := by
  rw [num_at hi,reflectPacket,sum_inner,Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left,reversed_inner hw hwi hh hi,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_div,← blaschke_real,quotient,den_erase hi w (-↑(w i)),sub_neg_eq_add,
      Complex.ofReal_add]
    have hp : den (S.erase i) w (-↑(w i)) ≠ 0 :=
      den_ne fun j _ => by rw [ne_eq,← Complex.ofReal_neg,Complex.ofReal_inj]; linarith [hw i,hw j]
    have hq : (w i:ℂ)+(w i:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith [hw i])
    have hr := Complex.ofReal_ne_zero.mpr (hw i).ne'
    field_simp
  · intro j hjS hj
    have he : product (S.erase j) w (w i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,hi⟩) (by simp [factor])
    rw [real_inner_smul_left,reversed_inner hw hwi hh hjS,he,zero_div,mul_zero,mul_zero]

theorem symmetric_zero (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hh : 0 < h)
    (hi : i ∈ S) (he : balance S w h T b i = -Real.exp (-w i*T/h)) :
    symmetric S w b h T (w i) = 0 := by
  have hn (j : ι) (_ : j ∈ S) : (w j:ℂ) ≠ -(w i:ℂ) := by
    rw [ne_eq,← Complex.ofReal_neg,Complex.ofReal_inj]
    linarith [hw i,hw j]
  have hf : inner ℝ (reflectPacket S w h b) (kernel (w i/h)) =
      -Real.exp (-w i*T/h)*(1 + inner ℝ (packet S w h b) (kernel (w i/h))) := by
    unfold balance at he
    linarith
  have he' : Complex.exp ((T/(2*h):ℝ)*(-↑(w i))) =
      Complex.exp ((T/(2*h):ℝ)*↑(w i)) * ↑(Real.exp (-w i*T/h)) := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [symmetric,he',← reflect_at hw hwi hh hi,hf,num_of_ne hn,rational_neg hw hh,
    Complex.ofReal_mul,Complex.ofReal_neg]
  ring

end BoundaryControl.Proof.Short
