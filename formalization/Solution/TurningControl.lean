module

public import Solution.TurningLayer

/-! Integrable tail error with explicit dependence on the scaled distance from the zero. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


def loss (M : ℝ) := 16*(M^2)^3
def tailError (M R : ℝ) := 4*((M^2)^2/R)+loss M/R

theorem loss_pos (hm : 1 ≤ M) : 0 < loss M := by
  have := zero_lt_one.trans_le hm
  unfold loss
  positivity

theorem tail_small (M : ℝ) : Tendsto (tailError M) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (M^2)^2)).div_atTop tendsto_id
  have h' := (tendsto_const_nhds (x := loss M)).div_atTop tendsto_id
  simpa [tailError,Function.comp_def] using! (h.const_mul 4).add h'

theorem tail_zone (M : ℝ) :
    ∀ᶠ R in atTop, 1 ≤ R ∧ (M^2)^2/R ≤ 1/2 :=
  (eventually_ge_atTop 1).and (((tendsto_const_nhds (x := (M^2)^2)).div_atTop
    tendsto_id).eventually_le_const (by norm_num))

theorem tail_bounds (hm : 1 ≤ M) (ht : 1 ≤ |t|) (hk : 0 < k)
    (hl : |t| ≤ M*k) (hd : |d| ≤ M) (hf : |f| * |t| ≤ M) :
    |beta k d| ≤ (M^2)^2/|t| ∧
    2*(|betaD k d f|+|theta k d*beta k d|) ≤ loss M/t^2 := by
  have ht' := zero_lt_one.trans_le ht
  have hm' := zero_lt_one.trans_le hm
  have hm2 : 1 ≤ M^2 := one_le_pow₀ hm
  have hp : (Real.sqrt k)⁻¹ ≤ M^2 := by
    rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos_of_pos hk)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk.le,one_pow]
    exact (ht.trans hl).trans (by
      rw [mul_comm k]; gcongr; exact (le_self_pow₀ hm (by decide : 2 ≠ 0)).trans
          (le_self_pow₀ hm2 (by decide : 2 ≠ 0)))
  obtain ⟨h₁,h₂⟩ := correction_bound hm2 hk hp (inv_nonneg.mpr ht'.le)
    (d := d) (f := f) (by
      rw [← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ ht']
      linarith only [mul_le_mul_of_nonneg_left hl hm'.le,mul_le_mul_of_nonneg_right hd ht'.le])
    (by
      rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ht')]
      linarith only [mul_le_mul_of_nonneg_left hl hm'.le,mul_le_mul_of_nonneg_right hf ht'.le])
  rw [div_eq_mul_inv]
  refine ⟨h₁,(mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_⟩
  rw [inv_pow,sq_abs,loss,div_eq_mul_inv]
  ring

theorem tail_control (hm : 1 ≤ M) (hr : 1 ≤ R) (hs : (M^2)^2/R ≤ 1/2)
    (h : ∀ t ∈ Icc x y, R ≤ |t| ∧ 0 < q t ∧ |t| ≤ M*q t ∧ |w t| ≤ M)
    (hd : ∀ t ∈ Ioo x y, ∃ f, HasDerivAt w f t ∧ |f| * |t| ≤ M) :
    Control x y ((M^2)^2/R) q w (fun t => -loss M/t) := by
  have hr' := zero_lt_one.trans_le hr
  have hn (t : ℝ) (ht : t ∈ Icc x y) := abs_pos.mp (hr'.trans_le (h t ht).1)
  refine ⟨by positivity,hs,continuousOn_const.div continuousOn_id hn,?_,?_⟩
  · intro t ht
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h _ ht
    apply (tail_bounds hm (hr.trans h₀) h₁ h₂ h₃ (f := 0) (by simp; linarith)).1.trans
    exact div_le_div_of_nonneg_left (sq_nonneg _) hr' h₀
  intro t ht
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h _ (Ioo_subset_Icc_self ht)
  obtain ⟨f,hf,hf'⟩ := hd t ht
  refine ⟨f,loss M/t^2,hf,?_,(tail_bounds hm (hr.trans h₀) h₁ h₂ h₃ hf').2⟩
  simpa using! (hasDerivAt_const t (-loss M)).div (hasDerivAt_id' t)
    (hn _ (Ioo_subset_Icc_self ht))

end BoundaryControl.Proof.Turning
