module

public import Solution.DetForm

/-! Normalized determinant bounds and vanishing of its secondary component along moving levels. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Amplitude

open Spectrum Turning Short Edge Distribution
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}


variable (B : Band L a c 0)
include B


theorem value_bound (G : Gapped L a c h) (he : 0 ≤ E) :
    0 < value B h E ∧ value B h E ≤ G.B.pref := by
  rw [value,dite_eq_left G.hh,cancel]
  have h := G.det_upper he
  exact ⟨mul_pos (G.y_pos he) (Real.exp_pos _),
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one])⟩

theorem cancel_zero (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : ∀ᶠ i in l₀, 0 ≤ β i) :
    Tendsto (fun i => cancel L (α i) a (β i)) l₀ (𝓝 0) := by
  have hj := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos (mul_pos B.hL B.κ_pos))
      (tendsto_inv_nhdsGT_zero.comp ha))
  refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_ hj
  filter_upwards [ha.eventually self_mem_nhdsWithin,hb] with i (hh : 0 < α i) he
  have h : L*Band.κ L a 0 ≤ BoundaryControl.A L a (β i) := by
    rw [← int_const_dx B.hL.le]
    exact integral_mono_ae (integrable_const _) (integrable_dx
      (root_smooth B.ha (B.shifted he)).continuousOn)
      ((ae_Icc L).mono fun _ hx => B.κ_le he hx)
  simp only [cancel,Function.comp_apply,Real.exp_le_exp,← div_eq_mul_inv,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_right h hh.le

theorem mismatch_zero (ha : Tendsto α l₀ (𝓝[>] 0)) (hb : ∀ᶠ i in l₀, 0 ≤ β i) :
    Tendsto (fun i => mismatch B (α i) (β i)) l₀ (𝓝 0) := by
  obtain ⟨M,hm⟩ := slow_band B
  have ht := (cancel_zero B ha hb).add
    (((ha.mono_right nhdsWithin_le_nhds).const_mul M).mul_const B.pref)
  rw [mul_zero,zero_mul,add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [ha.eventually hm,ha.eventually B.eventually_gap,
    ha.eventually self_mem_nhdsWithin,hb] with i hi hg (hh : 0 < α i) he
  let G : Gapped L a c (α i) := ⟨B,hh,hg⟩
  have H := hi _ he
  rw [Real.norm_eq_abs]
  exact (mismatch_bound B H).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (value_bound B G he).2 (mul_nonneg (zero_le_one.trans H.one) hh.le)))

end BoundaryControl.Proof.Endpoint.Amplitude
