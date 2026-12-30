module

public import Solution.NonpositiveEnd

/-! Construction of a positive-energy lift by a slower comparison gauge, including the small exponential loss along a prefix. -/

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

variable {k η θ U : ℝ}


def slower (a : ℝ → ℝ) (s x : ℝ) := a x - 2*s/a x

theorem slower_smooth (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hp : Positive L a) (s : ℝ) :
    ContDiffOn ℝ ∞ (slower a s) (Icc 0 L) :=
  ha.sub (contDiffOn_const.div ha (fun x hx => (hp x hx).ne'))

theorem slower_primitive (ha : ContinuousOn a (Icc 0 L)) (hp : Positive L a)
    (hx : x ∈ Icc 0 L) (s : ℝ) :
    F (slower a s) x = P x a - s*trace x a 0 := by
  rw [← F_positive hp hx]
  have hi := ha.mono (Icc_subset_Icc le_rfl hx.2)
  have hn : ∀ t ∈ Icc 0 x, a t ≠ 0 := fun t ht => (hp _ ⟨ht.1,ht.2.trans hx.2⟩).ne'
  have hg : ContinuousOn (fun t => 2*s/a t) (Icc 0 x) := continuousOn_const.div hi hn
  have he : trace x a 0 = ∫ t in (0:ℝ)..x, (a t)⁻¹ := by
    rw [trace,integral_dx hx.1]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro t ht
    simp only [rootInv,root_zero,p,abs_of_pos (hp t ⟨ht.1,ht.2.trans hx.2⟩),
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he,F,F,show slower a s = fun y => a y - 2*s/a y from rfl,
    intervalIntegral.integral_sub (hi.intervalIntegrable_of_Icc hx.1)
      (hg.intervalIntegrable_of_Icc hx.1)]
  simp_rw [div_eq_mul_inv (2*s) (a _),intervalIntegral.integral_const_mul]
  ring

theorem slower_gap (B : Band L a c 0) (hp : Positive L a) (hk : 1 < k)
    (hr : 0 < r) (hs : k^2*r ≤ (k-1)*2*m L a) (hx : x ∈ Icc 0 L) :
    (k-1)*r/2 ≤ V a x - r - V (slower a (k*r)) x := by
  have hn := hp x hx
  have he : V (slower a (k*r)) x =
      V a x - k*r + (k*r)^2/(a x)^2 := by
    simp only [V,p,div_pow,sq_abs,slower]
    field_simp
    ring
  have hv := mul_le_mul_of_nonneg_left (m_le B.ha.continuousOn hx)
    (show 0 ≤ (k-1)*2 by linarith)
  simp only [V,p,div_pow,sq_abs] at hv
  rw [he]
  have hb : (k*r)^2/(a x)^2 ≤ (k-1)*r/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (hs.trans hv) hr.le]
  linarith

end BoundaryControl.Proof.Short
