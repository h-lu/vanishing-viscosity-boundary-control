module

public import Solution.StressLimit

/-! Local Lipschitz control of the rapid weight for an arbitrary nonnegative twice differentiable gap. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Average

open Spectrum Turning Short Wave
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {J : Patch L a c} {f g : ℝ → ℝ}


def damper (f : ℝ → ℝ) (h x : ℝ) := Real.exp (-f x/h)

theorem width_small : Tendsto (fun h => width h / Real.sqrt h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hd := step_zero.sqrt
  rw [Real.sqrt_zero] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hp := step_pos hh
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by first | exact Real.sqrt_nonneg _ | exact div_nonneg (width_pos hh).le (Real.sqrt_nonneg _)) <;>
    rw [Real.sq_sqrt hp.le,div_pow,Real.sq_sqrt hh.le,width] <;>
    first
    | rw [le_div_iff₀ hh]; exact le_of_eq (by linear_combination -step h * fifth hh)
    | rw [div_le_iff₀ hh]; exact le_of_eq (by linear_combination step h * fifth hh)

theorem taylor_local (hf : ContDiffOn ℝ 2 f (Icc l r))
    (hs : l < s) (ht : t < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc s t, ∀ y ∈ Icc s t,
      |f y-f x-deriv f x*(y-x)| ≤ K*(y-x)^2 := by
  have h₀ := hf.mono (Ioo_subset_Icc_self (a := l) (b := r))
  have h₁ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mp h₀
  have hj := Icc_subset_Ioo hs ht
  obtain ⟨K,hK⟩ := (h₁.2.2.mono hj).exists_lipschitzOnWith (by decide)
    (convex_Icc _ _) isCompact_Icc
  refine ⟨K,K.coe_nonneg,fun x hx y hy => ?_⟩
  let g := fun t => f t - deriv f x*t
  have hc : ContinuousOn g (uIcc x y) :=
    (hf.continuousOn.mono ((uIcc_subset_Icc hx hy).trans (hj.trans
      Ioo_subset_Icc_self))).sub (continuousOn_const.mul continuousOn_id)
  have hd (z : ℝ) (hz : z ∈ Ioo (min x y) (max x y)) :
      ∃ d, HasDerivAt g d z ∧ |d| ≤ K * |y-x| := by
    have hz' : z ∈ uIcc x y := Ioo_subset_Icc_self hz
    have hi := uIcc_subset_Icc hx hy hz'
    have h₁ := (h₁.1.differentiableAt (isOpen_Ioo.mem_nhds (hj hi))).hasDerivAt
    refine ⟨_,h₁.sub ((hasDerivAt_id' z).const_mul _),?_⟩
    have hd := hK.dist_le_mul _ hi _ hx
    rw [Real.dist_eq,Real.dist_eq] at hd
    rw [mul_one]
    apply hd.trans (mul_le_mul_of_nonneg_left _ K.coe_nonneg)
    rcases le_total x y with he|he
    · rw [uIcc_of_le he] at hz'
      rw [abs_of_nonneg (sub_nonneg.mpr hz'.1),abs_of_nonneg (sub_nonneg.mpr he)]
      linarith [hz'.2]
    rw [uIcc_of_ge he] at hz'
    rw [abs_of_nonpos (sub_nonpos.mpr hz'.2),abs_of_nonpos (sub_nonpos.mpr he)]
    linarith [hz'.1]
  have h := variation hc hd left_mem_uIcc right_mem_uIcc
  rw [show f y - f x-deriv f x*(y-x) = g y-g x by unfold g; ring]
  rwa [mul_assoc,← sq,sq_abs] at h

end BoundaryControl.Proof.Endpoint.Average
