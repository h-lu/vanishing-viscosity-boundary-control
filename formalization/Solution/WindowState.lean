module

public import Solution.SignedColumn

/-! A representative and an exact unweighted norm formula for the state in each finite window. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Response

open Spectrum Turning Short Edge Distribution HalfLine Rescale InnerProductSpace
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {z₀ z₁ : HalfLine.Space}
variable {b₀ : Level L a c h → ℝ} {u₀ : Modes L a c h}


variable (G : Gapped L a c h) (B : Band L a c 0)

theorem summand_ae (S : Finset (Level L a c h)) (z : HalfLine.Space) (i : Level L a c h) :
    summand G B S i z =ᵐ[HalfLine.measure] fun t => scalar G B S z i * full i t := by
  rw [summand_eq]
  filter_upwards [Lp.coeFn_smul (scalar G B S z i) (column i),column_ae G.H i] with t hs ht
  rw [hs,Pi.smul_apply,ht,smul_eq_mul]

theorem state_ae (hn : Negative L a) (hg : Groups u₀ S b₀)
    (hz : ∀ i ∈ S, coefficient S z₀ i = b₀ i) :
    op G B S z₀ =ᵐ[HalfLine.measure] (Ioo 0 (L/h)).indicator
      (fun t => u₀.state (starTime L a) (L-h*t)) := by
  rw [op,sum_apply]
  refine (Lp.coeFn_finsetSum S (fun i => summand G B S i z₀)).trans ?_
  filter_upwards [(eventually_all_finset S).mpr (fun i _ => summand_ae G B S z₀ i)] with t ht
  rw [Finset.sum_apply,Finset.sum_congr rfl ht]
  by_cases hm : t ∈ Ioo 0 (L/h)
  · have hx := Ioo_subset_Icc_self (rev_in (Amplitude.scale_in G.hh hm))
    rw [indicator_of_mem hm,hg.state_real G.H hx]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [column_identity G B hn hm,hz i hi]
  simp [full,hm]

theorem state_norm (hn : Negative L a) (hg : Groups u₀ S b₀)
    (hz : ∀ i ∈ S, coefficient S z₀ i = b₀ i) :
    (∫ x, u₀.state (starTime L a) x^2 ∂dx L) = h * ‖op G B S z₀‖^2 := by
  let f := fun x => u₀.state (starTime L a) x^2
  have he : ‖op G B S z₀‖^2 = ∫ t, f (L-h*t) ∂dx (L/h) := by
    rw [norm_square _ (state_ae G B hn hg hz),← key_restrict,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioo 0 (L/h) <;> simp [ht,f]
  change (∫ x, f x ∂dx L) = _
  rw [he,integral_dx B.hL.le,integral_dx (div_pos B.hL G.hh).le,
    intervalIntegral.integral_comp_mul_left (fun y => f (L-y)) G.hh.ne',
    mul_zero,mul_div_cancel₀ L G.hh.ne',smul_eq_mul,mul_inv_cancel_left₀ G.hh.ne',
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

end BoundaryControl.Proof.Endpoint.Response
