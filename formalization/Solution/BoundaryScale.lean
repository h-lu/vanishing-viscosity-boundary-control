module

public import Solution.FrozenBound

/-! First-order frequency correction and quadratic errors on a shrinking interval at the controlled endpoint. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

variable {q : ℝ} {k : ℂ}


def waveNumber (q d : ℝ) (z : ℂ) := (q:ℂ)-d*z/(2*q)
def perturb (q d h x C M : ℝ) (z : ℂ) := C*x + h*M + d^2 * (‖z‖/(2*q))^2

theorem interval_error {f : ℝ → ℝ} (hL : 0 < L)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, |f t-f 0| ≤ C*x := by
  obtain ⟨C,hC⟩ := hf.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  refine ⟨C,C.coe_nonneg,fun x hx t ht => ?_⟩
  have he := hC.dist_le_mul t ⟨ht.1,ht.2.trans hx.2⟩ 0 (left_mem_Icc.mpr hL.le)
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at he
  exact he.trans (mul_le_mul_of_nonneg_left ht.2 C.coe_nonneg)

theorem primitive_error (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) :
    ∃ C : ℝ, ∀ x ∈ Icc 0 L, |F a x - a 0/2*x| ≤ C*x^2 := by
  obtain ⟨C,hC,hb⟩ := interval_error hL ha
  refine ⟨C/2, fun x hx => ?_⟩
  have hc := (ha.continuousOn.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have he : F a x - a 0/2*x = (∫ t in (0:ℝ)..x, a t-a 0)/2 := by
    rw [F,intervalIntegral.integral_sub hc intervalIntegrable_const,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← Real.norm_eq_abs]
  have hu (t) (ht : t ∈ uIoc 0 x) : ‖a t-a 0‖ ≤ C*x := by
    rw [uIoc_of_le hx.1] at ht
    rw [Real.norm_eq_abs]
    exact hb x hx _ (Ioc_subset_Icc_self ht)
  apply (div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_of_norm_le_const hu)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [sub_zero,abs_of_nonneg hx.1]
  ring

theorem perturb_bound (B : Band L a c 0) (hq : 0 < q) (he : V a 0 = q^2)
    (hb : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, |V a t-V a 0| ≤ C*x)
    (hh : 0 < h) (hd : 0 < d) (hx : x ∈ Icc 0 L) (ht : t ∈ Icc 0 x) (z : ℂ) :
    ‖(Q L a c h t:ℂ) - d*z - waveNumber q d z^2‖ ≤ perturb q d h x C B.N z := by
  have hx' : t ∈ Icc 0 L := ⟨ht.1,ht.2.trans hx.2⟩
  have hu : (Q L a c h t:ℂ)-d*z-waveNumber q d z^2 =
      ((↑(V a t - V a 0):ℂ) + ↑(h*W L a c t)) - (d*z/(2*q))^2 := by
    have := Complex.ofReal_ne_zero.mpr hq.ne'
    rw [Q,waveNumber,he]
    push_cast
    field_simp
    ring
  rw [hu,perturb]
  apply norm_sub_le_of_le
  · apply norm_add_le_of_le
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact hb x hx t ht
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (B.W_bound _ hx') hh.le
  rw [norm_pow,norm_div,norm_mul,norm_mul,Complex.norm_of_nonneg hd.le,
    Complex.norm_of_nonneg hq.le,show ‖(2:ℂ)‖ = 2 by norm_num, mul_div_assoc,mul_pow]

end BoundaryControl.Proof.Critical
