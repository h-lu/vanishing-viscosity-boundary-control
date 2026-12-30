module

public import Solution.TwinDelay

/-! A finite signed dual packet with bounded observation throughout the prescribed time interval. -/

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

def reflectOne (S : Finset ι) (w : ι → ℝ) (i : ι) :=
  2*w i / ((w i+1)*pivot S w i)

theorem reflectOne_inner (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hi : i ∈ S) :
    inner ℝ (reflectPacket S w 1 (reflectOne S w)) (kernel (w i/1)) =
      inner ℝ (kernel 1) (kernel (w i/1)) := by
  rw [reflectPacket,sum_inner,Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left,reversed_inner hw hwi zero_lt_one hi,reflectOne,
      ← show pivot S w i = product (S.erase i) w (w i) from rfl,
      div_one,gram zero_lt_one (hw i)]
    have hp := pivot_ne S hw hwi i
    have := hw i
    field_simp
    ring
  intro j hj hne
  have he : product (S.erase j) w (w i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,hi⟩) (by simp [factor])
  rw [real_inner_smul_left,reversed_inner hw hwi zero_lt_one hj,he,zero_div,mul_zero,mul_zero]

theorem reflectOne_norm (S : Finset ι) (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) :
    ‖packet S w 1 (reflectOne S w)‖ ≤ ‖kernel 1‖ := by
  obtain ⟨x,hx⟩ := reflect_span S w 1 (reflectOne S w)
  have hn := reflect_norm S hw hwi zero_lt_one (reflectOne S w)
  rw [hx] at hn
  have he : inner ℝ (packet S w 1 x) (packet S w 1 x) = inner ℝ (kernel 1) (packet S w 1 x) := by
    conv_lhs => lhs; rw [← hx]
    rw [packet,inner_sum,inner_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [real_inner_smul_right,real_inner_smul_right,reflectOne_inner hw hwi hi]
  rw [← hn]
  rcases (norm_nonneg (packet S w 1 x)).eq_or_lt with h|h
  · exact h.ge.trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  rw [← sq,← real_inner_self_eq_norm_sq,he]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem damped_reflection (S : Finset ι) (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |∑ i ∈ S, reflectOne S w i * Real.exp (-w i*u + -(w i)⁻¹*v) / (w i+1)| ≤ 1 := by
  let x := fun i => reflectOne S w i * Real.exp (-w i*u + -(w i)⁻¹*v)
  have he : inner ℝ (packet S w 1 x) (kernel 1) = ∑ i ∈ S, x i/(w i+1) := by
    rw [packet,sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_smul_left,div_one,gram (hw i) zero_lt_one,mul_one_div]
  rw [← he]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_right ((twin_delay S hw (reflectOne S w) hu hv).trans
    (reflectOne_norm S hw hwi)) (norm_nonneg _)).trans
  rw [← sq,kernel_norm_sq zero_lt_one]
  norm_num

def dual (S : Finset ι) (e : ι → ℝ) (Ω h T : ℝ) (i : ι) :=
  reflectOne S (node Ω ∘ e) i * Real.exp (-(node Ω (e i))⁻¹*(Ω*T/(2*h))) /
    (node Ω (e i)+1)

theorem dual_le (S : Finset ι) (he : ∀ i, 0 < w i) (hei : Function.Injective w)
    (hΩ : 0 < Ω) (hh : 0 < h) (ht : t ∈ Icc 0 T) :
    |signal S w h (dual S w Ω h T) t| ≤ 1 := by
  have h₁ := ht.1
  have h₂ := sub_nonneg.mpr ht.2
  have hr := damped_reflection S (fun i => node_pos hΩ (he i)) (node_injective hΩ he hei)
    (u := Ω*t/(2*h)) (v := Ω*(T-t)/(2*h)) (by positivity) (by positivity)
  apply le_trans _ hr
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : -(node Ω (w i))⁻¹*(Ω*T/(2*h)) + -w i*t/h =
      -node Ω (w i)*(Ω*t/(2*h)) + -(node Ω (w i))⁻¹*(Ω*(T-t)/(2*h)) := by
    rw [node_inv hΩ (he i),node]
    field_simp
    ring
  rw [dual,div_mul_eq_mul_div,mul_assoc,← Real.exp_add,hx]
  rfl

end BoundaryControl.Proof.Short
