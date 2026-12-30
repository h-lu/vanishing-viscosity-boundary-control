module

public import Solution.Axis

/-! The exact entire transfer, its global type, and its uniform bound on the imaginary axis. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


variable {e : ι → ℝ} {C : ℝ}

def Transfer (S : Finset ι) (e : ι → ℝ) (σ C : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ (∃ K : ℝ, 0 < K ∧
    ∀ z : ℂ, ‖den S e z * f z‖ ≤ K * Real.exp (σ*|z.re|)) ∧
    ∀ z : ℂ, z.re = 0 → ‖den S e z * f z‖ ≤ C

namespace Prepared
variable (M : Prepared S (radius Ω ∘ e) b h T d γ v)
  (A : Multiplier S (radius Ω ∘ e) b h T)
include M

theorem transferred (z : ℂ) :
    ‖A.transfer Ω z‖ * ‖den S (radius Ω ∘ e) (-(radial Ω z))‖ ≤
      Real.exp (T/(2*h)*(radial Ω z).re) * 6 := by
  have he := congrArg norm (A.transfer_formula (radial_sq Ω z))
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (M.upper A (radial_re _ _)) (Real.exp_pos _).le

theorem full_bound (hΩ : 0 < Ω) (he : ∀ i, 0 < e i) (z : ℂ) :
    ‖den S e z * A.transfer Ω z‖ ≤ 3^S.card * (Real.exp (T/(2*h)*Ω)*6) *
      Real.exp (T/(2*h)*|z.re|) := by
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (outside_den hΩ he S z) (norm_nonneg _)).trans
  rw [mul_assoc,mul_comm ‖den S (radius Ω ∘ e) (-(radial Ω z))‖]
  apply (mul_le_mul_of_nonneg_left (M.transferred A _) (by positivity)).trans
  rw [mul_assoc (3^S.card)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_right_comm (a := Real.exp (T/(2*h)*Ω)),← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  rw [Real.exp_le_exp,← mul_add,add_comm Ω]
  exact mul_le_mul_of_nonneg_left (radial_bound hΩ _) (div_pos M.hT
    (mul_pos (by norm_num) M.hh)).le

theorem axis (hΩ : 0 < Ω) (he : ∀ i, 0 < e i) (hz : z.re = 0) :
    ‖den S e z * A.transfer Ω z‖ ≤
      6 * Real.exp ((T-spanTime S (radius Ω ∘ e) h)*Ω/(2*h)) := by
  have hh := M.hh
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (axis_cancel hΩ he hz) (norm_nonneg _)).trans
  rw [mul_assoc,mul_comm ‖den S (radius Ω ∘ e) (-(radial Ω z))‖]
  apply (mul_le_mul_of_nonneg_left (M.transferred A _) (Real.exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add,mul_comm _ (6:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have ht : spanTime S (radius Ω ∘ e) h ≤ T := by
    apply le_trans _ (M.bound.trans (sub_le_self _ M.hγ.le))
    apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hh.le
    exact fun i _ => div_le_div_of_nonneg_left (by norm_num)
      (sub_pos.mpr (M.high i)) (sub_le_self _ M.hd.le)
  have hu := mul_le_mul_of_nonneg_left (radial_axis hΩ hz).1 (sub_nonneg.mpr ht)
  apply le_trans _ (div_le_div_of_nonneg_right hu (show 0 ≤ 2*h by positivity))
  simp only [spanTime,Function.comp_apply]
  field_simp
  exact le_of_eq (by ring)

theorem transfer (hΩ : 0 < Ω) (he : ∀ i, 0 < e i) :
    Transfer S e (T/(2*h)) (6 * Real.exp ((T-spanTime S (radius Ω ∘ e) h)*Ω/(2*h)))
      (A.transfer Ω) :=
  ⟨A.transfer_entire _,⟨3^S.card * (Real.exp (T/(2*h)*Ω)*6),by positivity,M.full_bound A hΩ he⟩,
    fun _ hz => M.axis A hΩ he hz⟩

end Prepared

end BoundaryControl.Proof.Short
