module

public import Solution.IntensityShift

/-! A summable majorant for the traces, including levels far outside the allowed patch. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}


def reserve (y : ℝ) (i : Level L a c h) := h/i.energy*(1+i.φ y^2)

theorem reserve_nonneg (G : Gapped L a c h) (y : ℝ) (i : Level L a c h) :
    0 ≤ reserve y i :=
  mul_nonneg (div_nonneg G.hh.le (G.positive _).le) (by positivity)

theorem reserve_bound (B : Band L a c 0) (hy : y ∈ Icc 0 L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h),
      (∑ i ∈ S, reserve y i) ≤ C := by
  let D := (1+B.C)*rootInv a 0 y
  have hn : 0 ≤ rootInv a 0 y := inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  refine ⟨B.traceBudget + |D|+1,add_pos_of_nonneg_of_pos
    (add_nonneg B.traceBudget_nonneg (abs_nonneg _)) zero_lt_one,?_⟩
  filter_upwards [B.eventually_gap,Ioc_mem_nhdsGT zero_lt_one] with h hb hh S
  let G : Gapped L a c h := ⟨B,hh.1,hb⟩
  have h₁ : (∑ i ∈ S, h/i.energy) ≤ B.traceBudget := G.trace_budget hh.2 S
  have h₂ := B.χ_upper hh.1 hb S le_rfl hy
  rw [χ_zero] at h₂
  have h₃ : diag S y ≤ |D| := h₂.trans
    ((mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_left B.cpos.le hh.2))
      hn).trans (le_abs_self _))
  simp only [reserve,mul_add,mul_one,Finset.sum_add_distrib]
  exact (add_le_add h₁ h₃).trans (le_add_of_nonneg_right zero_le_one)

theorem far_size {U V W F C A E Z : ℝ} (hE : 0 < E) (hC : 0 < C) (hA : 0 ≤ A)
    (ha : 1 ≤ A*E) (hk : 0 ≤ k) (hK : k ≤ K) (hr : |ρ| ≤ 1)
    (hw : |W| ≤ C*E) (hu : U^2 ≤ C*E + Z*V^2)
    (hz : 0 ≤ Z) (hf : F = (U+ρ*V)^2+k^2*V^2) :
    |W-F| ≤ (3*C+(2*Z+2+K^2)*A)*E*(1+V^2) := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [one_pow,sq_abs] at hb
  have hd : F ≤ 2*C*E + (2*Z+2+K^2)*V^2 := by
    rw [hf]
    linarith only [sq_nonneg (U-ρ*V),hu,mul_le_mul_of_nonneg_right hb (sq_nonneg V),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hK 2) (sq_nonneg V)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ F by rw [hf]; positivity)]
  have hm : 0 ≤ 2*Z+2+K^2 := by positivity
  linarith only [hw,hd,mul_nonneg (mul_nonneg hm hA) hE.le,
    mul_nonneg (mul_pos hC hE).le (sq_nonneg V),
    mul_le_mul_of_nonneg_right ha (mul_nonneg hm (sq_nonneg V))]

end BoundaryControl.Proof.Endpoint.Wave
