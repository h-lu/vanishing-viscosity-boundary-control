module

public import Solution.PoleCharge

/-! The lower rate at a finite limiting slope, without postulating a regular energy density at the edge. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}

namespace Endpoint

variable {ρ α b : ℝ}


theorem lower (B : Band L a c 0) (ht : tauReal L a < T)
    (hs : ∀ w ∈ Ioo 0 (m L a), speed L a w ≤ T) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal (Real.exp ((rate L a T-ε)/h)) ≤ cost L a c h T := by
  have hm := B.m_pos
  have hT := (tauReal_pos B.hL B.ha.continuousOn
    ((drift_sign B.hL B.ha.continuousOn).mp hm)).trans ht
  have he : 0 < ε/4 := by positivity
  have hC : 0 < m L a + 2*T + 1 := by positivity
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min hm (lt_min zero_lt_one (div_pos (half_pos hε) hC)))
  obtain ⟨hηm,hη₁,hη₂⟩ := (show η < m L a ∧ η < 1 ∧ η < ε/2/(m L a+2*T+1) by
    simpa only [lt_min_iff] using hη')
  have hη₃ := (lt_div_iff₀ hC).mp hη₂
  have hd : m L a-η ∈ Ioo 0 (m L a) := ⟨by linarith,by linarith⟩
  obtain ⟨ρ,hρ,hS⟩ := trim B ht hs hd he
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_add_of_pos_right T hη)
  obtain ⟨α,hα,hαρ,hαη,hαm,hA⟩ := past_edge B ht hs hu hρ hη
  obtain ⟨r,hr,hU⟩ := lift_small_h B.hL B.ha B.hc hm
  let g := min (ε/4) (α/2*(T+η-u))
  have hg : 0 < g := lt_min he (mul_pos (half_pos hα) (sub_pos.mpr hu'))
  have h₁ : 0 < m L a - α := sub_pos.mpr hαm
  filter_upwards [self_mem_nhdsWithin,B.eventually_gap,hU,hS,hA,edge_pole B (half_pos hα),
    (eventually_lt_nhds h₁).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (half_pos hα)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    poly_exp_gap (neg_neg_of_pos hg) ((Real.sqrt L+1)*(m L a+1+r)) 1] with
    h (hh : 0 < h) hb hU' hS' hA' hi' hl hf htop hx
  obtain ⟨i,hi⟩ := hi'
  obtain ⟨S,hj,hp⟩ := hS'
  obtain ⟨U⟩ := hU'
  obtain ⟨hi₁,hi₂⟩ := abs_lt.mp hi
  have hix : i.energy ∈ Icc (m L a-α) (m L a+α) := ⟨by linarith,by linarith⟩
  have hiS : i ∉ S := fun h => by linarith [hj _ h]
  simp only [zero_div,Real.exp_zero,mul_one,pow_one] at hx
  refine charge (ε := ε) (D := m L a+α) (t := T+η) (b := g) ⟨B,hh,hb⟩ hr U hT.le
    (by linarith) htop.le hiS (by linarith) (by linarith) (by linarith)
    (fun j hj' => by linarith [hj j hj']) ?_ ?_ hx
  · have hgap : g ≤ (m L a+α-i.energy)*(T+η-u) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hu'.le))
    linarith only [hgap,hA' S hj _ hix]
  have hlog := logProduct_mono (S := S) hh hd.1.le (show m L a-η ≤ i.energy by linarith)
    (fun j hj' => by linarith [hj _ hj'])
  have hir := rate_le hT.le hd
  unfold objective at hir
  have ham := mul_le_mul_of_nonneg_right (show i.energy ≤ m L a+η by linarith)
    (show 0 ≤ T+η by positivity)
  have hge : g ≤ ε/4 := min_le_left _ _
  linarith only [hir,hp,hlog,hη₃,ham,hge,mul_le_mul_of_nonneg_left hη₁.le hη.le]

end Endpoint


end BoundaryControl.Proof.Spectrum.Forward
