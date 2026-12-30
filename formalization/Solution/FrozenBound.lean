module

public import Solution.FrozenWave

/-! An absolute error for the two exponential branches, including a bound independent of the unknown solution. -/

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


theorem phase_le (hh : 0 < h) (hk : k.re ≤ q) (hx : 0 ≤ x) :
    ‖phase k q h x‖ ≤ 1 := by
  rw [phase,Complex.norm_exp,Real.exp_le_one_iff,Complex.div_ofReal_re,
    Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,Complex.sub_re,
    Complex.ofReal_re]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) hx) hh.le

theorem frozen_pair (H : Medium L a c h) (hk : |k.re| ≤ q) (hx : x ∈ Icc 0 L)
    (hb : ∀ t ∈ Icc 0 x, freeze q h t * ‖H.Y z t‖ ≤ M)
    (he : ∀ t ∈ Icc 0 x, ‖(Q L a c h t:ℂ) - z - k^2‖ ≤ K) :
    ‖(freeze q h x * H.Y z x)*(2*k) - (phase k q h x-phase (-k) q h x)‖ ≤ 2*(K*x/h)*M := by
  have h₁ := frozen_step H ((le_abs_self _).trans hk) hx hb he
  have h₂ := frozen_step (k := -k) H (by rw [Complex.neg_re]; exact (neg_le_abs _).trans hk)
    hx hb (fun t ht => by rw [neg_sq]; exact he _ ht)
  convert norm_sub_le_of_le h₁ h₂ using 2 <;> ring

theorem frozen_bound (H : Medium L a c h) (hq : 0 < q)
    (hk : q/2 ≤ k.re) (hk' : k.re ≤ q) (hx : x ∈ Icc 0 L)
    (he : ∀ t ∈ Icc 0 x, ‖(Q L a c h t:ℂ) - z - k^2‖ ≤ K) (hs : K*x/h ≤ q/4) :
    ‖(freeze q h x * H.Y z x)*(2*k) - (phase k q h x-phase (-k) q h x)‖ ≤
      2*(K*x/h)*(4/q) := by
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have hn : 0 ≤ K := (norm_nonneg _).trans (he _ (left_mem_Icc.mpr hx.1))
  have hf : ContinuousOn (fun t => freeze q h t * ‖H.Y z t‖) (Icc 0 x) :=
    (show Continuous (freeze q h) by unfold freeze; fun_prop).continuousOn.mul
      (((H.system z).fc.mono hi).norm)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.1) hf
  let M := freeze q h t * ‖H.Y z t‖
  have hm : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hb : ∀ u ∈ Icc 0 x, freeze q h u * ‖H.Y z u‖ ≤ M := fun _ hu => hmax hu
  have ht' := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have h₀ : |k.re| ≤ q := abs_le.mpr ⟨by linarith,hk'⟩
  have hsub := frozen_pair H h₀ (hi ht) (fun _ hu => hb _ (ht' hu))
    (fun _ hu => he _ (ht' hu))
  have ht₁ : K*t/h ≤ q/4 := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.2 hn) H.hh.le).trans hs
  have hsub' := norm_le_norm_sub_add _ _ |>.trans (add_le_add hsub
    (norm_sub_le_of_le (phase_le H.hh hk' ht.1) (phase_le H.hh (k := -k)
      (by rw [Complex.neg_re]; linarith) ht.1)))
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (show 0 ≤ freeze q h t from (Real.exp_pos _).le),
    norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hsub'
  have hq' : q ≤ 2*‖k‖ := by linarith [Complex.re_le_norm k]
  have hu : M ≤ 4/q := by
    rw [le_div_iff₀ hq]
    change M * (2*‖k‖) ≤ _ at hsub'
    linarith only [hsub',mul_le_mul_of_nonneg_left hq' hm,mul_le_mul_of_nonneg_right ht₁ hm]
  exact frozen_pair H h₀ hx (fun _ hr => (hb _ hr).trans hu) he

end BoundaryControl.Proof.Critical
