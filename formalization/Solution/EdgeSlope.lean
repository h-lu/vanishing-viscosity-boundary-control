module

public import Solution.Trim

/-! Extending the slope estimate past the spectral edge on the retained finite set. -/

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


theorem pair_le (hh : 0 < h) (hρ : 0 < ρ) (hα : 0 < α) (hd : 0 < d) (hx : d ≤ x)
    (hδ : x-d ≤ 2*α) (hE : ρ/2 ≤ E-x) :
    h/(E+x)+h/(E+ -x) ≤ (1+4*α/ρ)*(h/(E+d)+h/(E+ -d)) := by
  have he : 0 < E := by linarith
  have hd' : 0 < E+ -d := by linarith
  have hx' : 0 < E+ -x := by linarith
  rw [mul_add]
  apply add_le_add
  · apply (div_le_div_of_nonneg_left hh.le (by positivity) (add_le_add_right hx E)).trans
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ hx' hd',mul_right_comm _ h _,mul_comm _ h]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hρ]
  linarith only [mul_le_mul_of_nonneg_right hδ hρ.le,mul_le_mul_of_nonneg_left hE hα.le]

theorem compare (hh : 0 < h) (hρ : 0 < ρ) (hα : 0 < α) (hαρ : α < ρ/2)
    (hαm : α < m L a) (he : ∀ j ∈ S, m L a+ρ < j.energy)
    (hx : x ∈ Icc (m L a-α) (m L a+α)) :
    finiteSpeed S x ≤ (1+4*α/ρ)*finiteSpeed S (m L a-α) := by
  rw [finiteSpeed,finiteSpeed,weight,weight,weight,weight,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => pair_le hh hρ hα (sub_pos.mpr hαm) hx.1
    (by linarith [hx.2]) (by linarith [hx.2,he _ hj]))

theorem past_edge (B : Band L a c 0) (ht : tauReal L a < T)
    (hs : ∀ w ∈ Ioo 0 (m L a), speed L a w ≤ T) (hu : T < u) (hρ : 0 < ρ)
    (hη : 0 < η) :
    ∃ α : ℝ, 0 < α ∧ α < ρ/4 ∧ α < η ∧ α < m L a ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h), (∀ j ∈ S, m L a+ρ < j.energy) →
        ∀ x ∈ Icc (m L a-α) (m L a+α), logProduct S (m L a+α)-logProduct S x ≤
          (m L a+α-x)*u := by
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  have ha : ∀ᶠ α in 𝓝[>] (0:ℝ), (1+4*α/ρ)*v < u :=
    ((continuous_const.add ((continuous_const.mul continuous_id).div_const ρ)).mul
      continuous_const).continuousWithinAt (gt_mem_nhds (by simpa using hv'))
  have hw : ∀ᶠ α in 𝓝[>] (0:ℝ), 0 < α ∧ α < ρ/4 ∧ α < η ∧ α < m L a := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < ρ/4 by positivity)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds B.m_pos).filter_mono nhdsWithin_le_nhds] with α h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨α,⟨hα,hαρ,hαη,hαm⟩,hc⟩ := (hw.and ha).exists
  have hD : m L a-α ∈ Ioo 0 (m L a) := ⟨by linarith,by linarith⟩
  refine ⟨α,hα,hαρ,hαη,hαm,?_⟩
  filter_upwards [self_mem_nhdsWithin,slope_below B ht hs hD hv] with h (hh : 0 < h) hf S he x hx
  have hg (j) (hj : j ∈ S) : m L a+α < j.energy := by linarith [he _ hj]
  have hx' := hD.1.le.trans hx.1
  have hi : IntervalIntegrable (finiteSpeed S) volume x (m L a+α) := ((finiteSpeed_cont hg).mono (Icc_subset_Icc_left hx')).intervalIntegrable_of_Icc hx.2
  rw [← finiteSpeed_integral hx' hx.2 hg,← smul_eq_mul,← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hx.2 hi intervalIntegrable_const (fun y hy => ?_)
  exact (compare hh hρ hα (by linarith) hαm he (Icc_subset_Icc_left hx.1 hy)).trans
    ((mul_le_mul_of_nonneg_left (hf S _ (right_mem_Icc.mpr hD.1.le))
      (show 0 ≤ 1+4*α/ρ by positivity)).trans hc.le)

end Endpoint


end BoundaryControl.Proof.Spectrum.Forward
