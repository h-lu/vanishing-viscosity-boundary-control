module

public import Solution.ShiftGap

/-! Exponential suppression off the contacts. Even the sum without the viscosity factor tends uniformly to zero. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Distribution

open Spectrum Turning Short Wave Average Edge
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {U W₀ : Set ℝ}


theorem complement_bound (G : Gapped L a c h) (hh : h ≤ 1)
    (hd : 0 < δ) (hs : h*G.B.N ≤ δ) (hm : 0 < M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ K)
    (ht : ∀ i ∈ S, adjusted L a i.energy - 2*BoundaryControl.d L a (i.energy+2*δ) ≤
      -δ-δ*i.energy) :
    (∑ i ∈ S, Endpoint.charge i) ≤
      (G.B.attenuationFactor δ M K * (2/δ)^2 * G.B.traceBudget)*Real.exp (-δ/h) := by
  have hp := G.B.attenuationFactor_pos δ hm.le K
  calc
    _ ≤ ∑ i ∈ S, (G.B.attenuationFactor δ M K * ((2/δ)^2 * Real.exp (-δ/h) *
        (h/i.energy))) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (mul_le_mul_of_nonneg_right (G.flux_decay hh hd hs hm.le hb hr i)
        (Real.exp_pos _).le).trans ?_
      have he := exp_weight G.hh (G.positive i) hd (ht i hi)
      rw [sub_div,sub_eq_add_neg,Real.exp_add,← neg_div,← neg_mul] at he
      linarith only [mul_le_mul_of_nonneg_left he hp.le]
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (G.trace_budget hh S)
        (show 0 ≤ G.B.attenuationFactor δ M K * (2/δ)^2 * Real.exp (-δ/h) by positivity)
      linarith only [h]

variable (B : Band L a c 0)
include B


theorem outside (ho : IsOpen U) (hu : Z L a ⊆ U) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h), (∀ i ∈ S, i.energy ∉ U) →
      (∑ i ∈ S, Endpoint.charge i) ≤ ε := by
  obtain ⟨δ,hd,ht⟩ := shift_gap B ho hu
  obtain ⟨M,hm,hb⟩ := Q_deriv_bound B
  obtain ⟨K,_,hr⟩ := exists_p_bound B.ha.continuousOn
  have hg := exp_gap (neg_lt_zero.mpr hd) he (B.attenuationFactor δ M K*(2/δ)^2*B.traceBudget)
  filter_upwards [hg,B.eventually_gap,Ioc_mem_nhdsGT (div_pos hd B.npos),Ioc_mem_nhdsGT zero_lt_one]
    with h hx hb' hs hh S hi
  let G : Gapped L a c h := ⟨B,hh.1,hb'⟩
  have hl := (le_div_iff₀ B.npos).mp hs.2
  rw [zero_div,Real.exp_zero,mul_one] at hx
  exact (complement_bound G hh.2 hd hl hm (hb h hh.1 hh.2) hr
    (fun i hj => ht _ (G.energy_shift i (show h*B.N ≤ 2*δ by linarith)) (hi i hj))).trans hx.le

end BoundaryControl.Proof.Endpoint.Distribution
