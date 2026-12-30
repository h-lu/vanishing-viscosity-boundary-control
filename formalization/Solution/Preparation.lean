module

public import Solution.Nonvanishing

/-! Choosing the two lines uniformly for all finite families with a strict time margin. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


def spanTime (S : Finset ι) (w : ι → ℝ) (h : ℝ) := h * ∑ i ∈ S, 2/(w i)

theorem clearance_of_span (hh : 0 < h) (ht : 0 < T) (hg : 0 < γ) (hg' : 2*γ < T)
    (hd : 0 < d) (hd' : T*d ≤ γ*Ω) (hs : h ≤ d)
    (hw : ∀ i, Ω ≤ w i) (hwi : Function.Injective w) (hb : spanTime S w h ≤ T-2*γ) :
    Clearance S w h T d γ := by
  have hΩ : 0 < Ω := pos_of_mul_pos_right ((mul_pos ht hd).trans_le hd') hg.le
  have hu : d < Ω :=
    (mul_lt_mul_iff_right₀ ht).mp (hd'.trans_lt (mul_lt_mul_of_pos_right (by linarith) hΩ))
  have h₁ (i : ι) : (T-2*γ) * (2/(w i-d)) ≤ (T-γ) * (2/w i) := by
    have hq := hw i
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr (hu.trans_le hq))
      (hΩ.trans_le hq)]
    linarith only [hd',mul_le_mul_of_nonneg_left hq hg.le,mul_pos hg hd]
  refine ⟨hh,ht,hd,hg,hs,fun i => hu.trans_le (hw i),hwi,?_⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hg')
  have he := Finset.sum_le_sum (s := S) (fun i _ => h₁ i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at he
  have h₂ := mul_le_mul_of_nonneg_left he hh.le
  rw [mul_left_comm h,mul_left_comm h (T-γ)] at h₂
  apply h₂.trans
  rw [mul_comm (T-2*γ)]
  exact mul_le_mul_of_nonneg_left hb (by linarith)

theorem prepare (ht : 0 < T) (hg : 0 < γ) (hg' : 2*γ < T) (hΩ : 0 < Ω) :
    ∃ d v : ℝ, 0 < d ∧ 0 < v ∧ v < Ω/2 ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (S : Finset ι) (w : ι → ℝ), (∀ i, Ω ≤ w i) →
        Function.Injective w → spanTime S w h ≤ T-2*γ →
        ∃ b : ι → ℝ, Prepared S w b h T d γ v ∧ Nonempty (Multiplier S w b h T) := by
  obtain ⟨d,hd,hd'⟩ := exists_between (div_pos (mul_pos hg hΩ) ht)
  obtain ⟨v,hv,hv'⟩ := exists_between
    (lt_min hd (lt_min (half_pos hΩ) (div_pos (mul_pos hg hd) ht)))
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ ht] at hv'
  have hx : T*v + -γ*d < 0 := by linarith [hv'.2.2]
  have h₁ := exp_gap hx (by norm_num : (0:ℝ) < 1/8) (2*costFactor γ)
  have h₂ := exp_gap (show -γ*v < 0 by nlinarith) (by norm_num : (0:ℝ) < 1/16) 1
  refine ⟨d,v,hd,hv,hv'.2.1,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds,h₁,h₂,
    (lateFactor_zero hd hg).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with h (hh : 0 < h) hs h₁' h₂' hf S w hw hwi hb
  have M := clearance_of_span hh ht hg hg' hd
    (by rw [mul_comm]; exact (lt_div_iff₀ ht).mp hd' |>.le)
    (hs.trans hv'.1).le hw hwi hb
  obtain ⟨b,hb',A⟩ := M.multiplier hf
  simp only [zero_div,Real.exp_zero,mul_one,one_mul] at h₁' h₂'
  refine ⟨b,⟨M,hs.le,hv'.1.le,?_,h₂'.le⟩,A⟩
  apply (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le).trans
  rw [add_div,Real.exp_add] at h₁'
  unfold lateFactor
  linarith only [h₁']

end BoundaryControl.Proof.Short
