module

public import Solution.Tilt

/-! A Laplace evaluation on a finite span controls its norm. Separate formulas cover a tilt below all poles and a tilt crossing one pole. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine.Tilt

variable {ι κ : Type} {A : Finset ι} {r b : ι → ℝ} {S : Finset κ} {w : κ → ℝ}
variable {u v a d s t h : ℝ} {F G : ℝ → ℝ}


theorem synth_eval (A : Finset ι) (r b : ι → ℝ) (hr : ∀ i ∈ A, 0 < r i) (hs : 0 < s) :
    inner ℝ (kernel s) (synth A r b) = ∑ i ∈ A, b i / (r i+s) := by
  rw [real_inner_comm,synth,sum_inner]
  exact Finset.sum_congr rfl (fun i hi => by rw [real_inner_smul_left,
    gram (hr i hi) hs,mul_one_div])

theorem Contractive.source (hf : Contractive F) (A : Finset ι) (r b : ι → ℝ)
    (hr : ∀ i ∈ A, 0 < r i) (y : Space)
    (hm : ∀ i ∈ A, inner ℝ (kernel (r i)) (synth A r b) =
      F (r i) * inner ℝ (kernel (r i)) y) :
    ‖synth A r b‖ ≤ ‖y‖ := by
  have hs : ‖synth A r b‖^2 = inner ℝ (synth A r (scaled r b F)) y := by
    rw [← real_inner_self_eq_norm_sq]
    conv => lhs; lhs; rw [synth]
    conv => rhs; lhs; rw [synth]
    rw [sum_inner,sum_inner]
    exact Finset.sum_congr rfl fun i hi => by
      rw [real_inner_smul_left,hm i hi,real_inner_smul_left,scaled,mul_assoc]
  rcases (norm_nonneg (synth A r b)).eq_or_lt with hn|hn
  · exact hn.symm.trans_le (norm_nonneg _)
  apply le_of_mul_le_mul_left _ hn
  rw [← sq,hs]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hf.norm A r b hr) (norm_nonneg _)))

theorem product_pos (S : Finset κ) (hd : 0 ≤ d) (hw : ∀ k ∈ S, d < w k) :
    0 < product S w (-d) := by
  refine Finset.prod_pos (fun i hi => ?_)
  rw [factor,sub_neg_eq_add,← sub_eq_add_neg]
  have hi' := hw i hi
  exact div_pos (by linarith) (sub_pos.mpr hi')

theorem regular_bound (A : Finset ι) (r b : ι → ℝ) (hr : ∀ i ∈ A, 0 < r i)
    (S : Finset κ) (hd : 0 ≤ d) (hw : ∀ k ∈ S, d < w k) (hv : 0 < v)
    (he : ∀ s > 0, (∑ i ∈ A, b i / (r i+s)) = product S w (s-d)/(v+s)) :
    ‖synth A r b‖ ≤ product S w (-d) * ‖kernel v‖ := by
  have hp := product_pos S hd hw
  rw [← Real.norm_of_nonneg hp.le,← norm_smul]
  refine Contractive.source (shifted_contractive S hd hw) A r b hr _ ?_
  intro i hi
  rw [synth_eval A r b hr (hr i hi),he _ (hr i hi),real_inner_smul_right,
    gram (hr i hi) hv,add_comm (r i) v,shifted]
  field_simp

theorem crossed_bound (A : Finset ι) (r b : ι → ℝ) (hr : ∀ i ∈ A, v < r i)
    (S : Finset κ) (hd : 0 ≤ d) (hw : ∀ k ∈ S, d < w k) (hv : 0 < v)
    (he : ∀ s > v, (∑ i ∈ A, b i / (r i+s)) =
      (product S w (s-d)-product S w (v-d))/(s-v)) :
    ‖synth A r b‖ ≤ product S w (-d) * ‖kernel v‖ := by
  have hp := product_pos S hd hw
  have hr' : ∀ i ∈ A, 0 < r i := fun i hi => hv.trans (hr i hi)
  let b' := fun i => (product S w (-d))⁻¹*b i
  have heq : synth A r b' = (product S w (-d))⁻¹ • synth A r b := by
    simp only [synth,b',Finset.smul_sum,smul_smul]
  have hx : ‖synth A r b'‖^2 ≤ 1/(2*v) := by
    refine Contractive.remainder (shifted_contractive S hd hw) A r b' hr' hv
      (fun i hi => (hr i hi).ne') rfl ?_
    intro i hi
    rw [heq,real_inner_smul_right,synth_eval A r b hr' (hr' i hi),he _ (hr i hi),
      shifted,shifted]
    ring
  rw [← kernel_norm_sq hv] at hx
  rw [heq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le] at hx
  exact (inv_mul_le_iff₀ hp).mp (le_of_sq_le_sq hx (norm_nonneg _))

end BoundaryControl.Proof.HalfLine.Tilt
