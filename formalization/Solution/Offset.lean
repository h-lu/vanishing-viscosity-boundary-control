module

public import Solution.Suffix

/-! Signed gauge differences on arbitrary subintervals and on terminal intervals of one sign. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {y : ℝ}


theorem signed_diff (hb : ContinuousOn b (Icc 0 L)) (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc x L) : F b y-F b x = ∫ t in x..y, b t/2 := by
  rw [F,F,← integral_dx (hx.1.trans hy.1),← integral_dx hx.1,← sub_div,
    cell_diff hb hx hy,intervalIntegral.integral_div]

def offset (a b : ℝ → ℝ) (x : ℝ) := P x a - F b x

theorem offset_diff (ha : ContinuousOn a (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L))
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc x L) :
    offset a b y - offset a b x = ∫ t in x..y, p a t - b t/2 := by
  have hs := Icc_subset_Icc hx.1 hy.2
  rw [offset,offset,sub_sub_sub_comm,signed_diff hb hx hy,P,P,cell_diff (cont_p ha) hx hy,
    intervalIntegral.integral_sub
      (((cont_p ha).mono hs).intervalIntegrable_of_Icc hy.1)
      (((hb.div_const 2).mono hs).intervalIntegrable_of_Icc hy.1)]

namespace Shift
variable (H : Shift L a c b f μ)
include H

theorem offset_mono : MonotoneOn (offset a b) (Icc 0 L) := by
  intro x hx y hy hxy
  rw [← sub_nonneg,offset_diff H.ha.continuousOn H.hb.continuousOn hx ⟨hxy,hy.2⟩]
  apply intervalIntegral.integral_nonneg hxy
  intro t ht
  exact sub_nonneg.mpr ((div_le_div_of_nonneg_right (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (H.drift_le ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩).1)

theorem suffix_plus (hx : x ∈ Icc 0 L) (hp : ∀ y ∈ Icc x L, 0 ≤ b y) :
    offset a b L ≤ offset a b x + L*Real.sqrt μ := by
  have hs := Icc_subset_Icc hx.1 (le_refl L)
  have hi := ((cont_p H.ha.continuousOn).sub (H.hb.continuousOn.div_const 2)).mono hs
  rw [← sub_le_iff_le_add',offset_diff H.ha.continuousOn H.hb.continuousOn hx (right_mem_Icc.mpr hx.2)]
  have he (t) (ht : t ∈ Icc x L) : p a t-b t/2 ≤ Real.sqrt μ := by
    have hd := (H.drift_le (hs ht)).2
    rw [show p b t = |b t|/2 from rfl,abs_of_nonneg (hp t ht)] at hd
    linarith
  apply (intervalIntegral.integral_mono_on hx.2 (hi.intervalIntegrable_of_Icc hx.2)
    intervalIntegrable_const he).trans
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hx.1) (Real.sqrt_nonneg _)

theorem suffix_minus (hx : x ∈ Icc 0 L) (hp : ∀ y ∈ Icc x L, b y ≤ 0) :
    P L a-P x a ≤ F b x - F b L + L*Real.sqrt μ := by
  have hb : ContinuousOn (-b) (Icc 0 L) := H.hb.continuousOn.neg
  have hs := Icc_subset_Icc hx.1 (le_refl L)
  have hi := ((cont_p H.ha.continuousOn).sub (hb.div_const 2)).mono hs
  have he (t) (ht : t ∈ Icc x L) : p a t-(-b) t/2 ≤ Real.sqrt μ := by
    have hd := (H.drift_le (hs ht)).2
    rw [show p b t = |b t|/2 from rfl,abs_of_nonpos (hp t ht)] at hd
    simp only [Pi.neg_apply]
    linarith
  have hc := intervalIntegral.integral_mono_on (μ := volume) hx.2 (hi.intervalIntegrable_of_Icc hx.2)
    intervalIntegrable_const he
  simp only [Pi.sub_apply] at hc
  rw [← offset_diff H.ha.continuousOn hb hx (right_mem_Icc.mpr hx.2),
    intervalIntegral.integral_const,smul_eq_mul] at hc
  have hu (t) : F (-b) t = -F b t := by simp [F,intervalIntegral.integral_neg,neg_div]
  rw [offset,offset,hu,hu] at hc
  linarith only [hc,mul_nonneg hx.1 (Real.sqrt_nonneg μ)]

end Shift

end BoundaryControl.Proof.Short
