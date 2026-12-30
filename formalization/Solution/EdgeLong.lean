module

public import Solution.EdgeFactor

/-! Both rescaled tails are long once the energy drop is a large multiple of h. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


theorem constants (hk : 0 < k) (hn : 0 < N) :
    ∃ M : ℝ, 1 ≤ M ∧ N ≤ M*k ∧ N^2 ≤ M*k ∧ 2*N^2 ≤ M := by
  obtain ⟨M,hM,hm,ht⟩ := major_factor hn hk hn
  rw [← sq] at ht
  have h := le_max_left M (2*N^2)
  exact ⟨_,hM.trans h,hm.trans (mul_le_mul_of_nonneg_right h hk.le),
    ht.trans (mul_le_mul_of_nonneg_right h hk.le),le_max_right _ _⟩

theorem length_threshold (hk : 0 < k) (N : ℝ) (R : ℝ) :
    ∀ᶠ K in atTop, R^3*(2*N)^3 ≤ K^2*k :=
  ((tendsto_pow_atTop (n := 2) (by decide : (2:ℕ) ≠ 0)).atTop_mul_const hk).eventually
    (eventually_ge_atTop _)

theorem long_side (hk : 0 < k) (hn : 0 < N) (hr : 0 < r) (hh : 0 < h)
    (hK : 0 < K) (ht : R^3*(2*N)^3 ≤ K^2*k) (hs : K*h ≤ r^2)
    (hd : r/(2*N) ≤ x) (hw : k*r ≤ y) :
    R^3*h^2 ≤ x^3*y := by
  have ha : R^3*h^2 ≤ (r/(2*N))^3*(k*r) := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg h),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hK hh).le hs 2) hk.le]
  exact ha.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 3) hw (by positivity)
    (by have := (show 0 < r/(2*N) by positivity).trans_le hd; positivity))

theorem window_long (U : Window L y z E r k N (Q L a c h)) (B : Band L a c 0)
    (hh : 0 < h) (hm : 1 ≤ M) (h₁ : N ≤ M*k) (h₂ : N^2 ≤ M*k) (h₃ : 2*N^2 ≤ M)
    (hK : 0 < K) (ht : R^3*(2*N)^3 ≤ K^2*k) (hs : K*h ≤ r^2) :
    ∃ b, Regular M L y b h a c E ∧ Long R L y b h (D L (Q L a c h)) := by
  obtain ⟨b,hb,he,hd,hj⟩ := U.branch (q_smooth B h)
  have hu {x y : ℝ} := long_side (x := x) (y := y) U.slope U.large_pos U.size hh hK ht hs
  have hw := U.deriv b (Ioo_subset_Icc_self hb)
  exact ⟨b,U.cross B hh hb he hm h₁ h₂ h₃,hu hd hw,hu hj hw⟩

end BoundaryControl.Proof.Endpoint.Edge
