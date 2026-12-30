module

public import Solution.Evolution
public import Solution.Tube

/-! Quantitative estimates along a reverse characteristic staying away from both ends. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Parabolic

variable {L T h t x : ℝ} {a b : ℝ → ℝ}

structure Bounds (L T : ℝ) (a b : ℝ → ℝ) extends Tube L T a where
  hL : 0 < L
  hT : 0 < T
  K : ℝ
  one : 1 ≤ K
  drift : ∀ x ∈ Icc 0 L, |a x| ≤ K
  pot : ∀ x ∈ Icc 0 L, |b x| ≤ K
  lip : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |a x - a y| ≤ K * |x-y|

theorem exists_bounds (hL : 0 < L) (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hb : ContinuousOn b (Icc 0 L)) (ht : ENNReal.ofReal T < tau L a / 2) :
    Nonempty (Bounds L T a b) := by
  obtain ⟨p⟩ := exists_tube ha.continuousOn ht
  obtain ⟨C,hC⟩ := ha.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  let K := max (max 1 (C:ℝ)) (max A B)
  refine ⟨⟨p,hL,hT,K,?_,?_,?_,?_⟩⟩
  · exact le_max_of_le_left (le_max_left _ _)
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hA x hx).trans (le_max_of_le_right (le_max_left _ _))
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hB x hx).trans (le_max_of_le_right (le_max_right _ _))
  · intro x hx y hy
    rw [← Real.dist_eq,← Real.dist_eq]
    exact (hC.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_right _ _)) dist_nonneg)

namespace Bounds

variable (B : Bounds L T a b)

def M := 4 * B.K
def H := 6 * B.K
def D := B.K + 4 * B.K * L
def r (β t : ℝ) := B.K * Real.exp (-β*t)
def α := (B.δ/2)^2
def cut := B.K * (B.δ/2)^2
def ζ := B.r B.H T * B.δ^2
def η := B.δ * Real.exp (-B.H*T) / 4
def ρ := B.K * B.η^2

theorem k_pos : 0 < B.K := zero_lt_one.trans_le B.one
theorem m_pos : 0 < B.M := mul_pos (by norm_num) B.k_pos
theorem H_pos : 0 < B.H := mul_pos (by norm_num) B.k_pos
theorem d_one : 1 ≤ B.D := B.one.trans (le_add_of_nonneg_right
  (mul_nonneg (mul_nonneg (by norm_num) B.k_pos.le) B.hL.le))
theorem d_pos : 0 < B.D := zero_lt_one.trans_le B.d_one
theorem r_pos (β t : ℝ) : 0 < B.r β t := mul_pos B.k_pos (Real.exp_pos _)
theorem α_pos : 0 < B.α := pow_pos (half_pos B.pos) _
theorem big (hx : x ∈ Ioo 0 L) : b x < B.M :=
  ((le_abs_self _).trans (B.pot x (Ioo_subset_Icc_self hx))).trans_lt
    (by unfold M; linarith [B.k_pos])
include B in
theorem at_zero : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr B.hT.le
include B in
theorem at_end : T ∈ Icc 0 T := right_mem_Icc.mpr B.hT.le
theorem inside (ht : t ∈ Icc 0 T) : B.γ t ∈ Icc 0 L :=
  Ioo_subset_Icc_self (B.toTube.mem ht)
theorem distance (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) : |x-B.γ t| ≤ L := by
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (B.inside ht).1).trans hx.2,
    (sub_le_self _ hx.1).trans (B.inside ht).2⟩
theorem δ_le : B.δ ≤ L := (B.left 0 B.at_zero).trans (B.inside B.at_zero).2

theorem r_le (ht : 0 ≤ t) : B.r B.H t ≤ B.K :=
  mul_le_of_le_one_right B.k_pos.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.H_pos.le) ht))

theorem r_ge (ht : t ≤ T) : B.r B.H T ≤ B.r B.H t :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr B.H_pos.le))) B.k_pos.le

theorem η_pos : 0 < B.η :=
  div_pos (mul_pos B.pos (Real.exp_pos _)) (by norm_num)

theorem η_le : B.η ≤ B.δ / 4 := by
  unfold η
  gcongr
  exact mul_le_of_le_one_right B.pos.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.H_pos.le) B.hT.le))

theorem ρ_pos : 0 < B.ρ := mul_pos B.k_pos (sq_pos_of_pos B.η_pos)
theorem ρ_lt : B.ρ < B.cut := mul_lt_mul_of_pos_left
  (pow_lt_pow_left₀ (B.η_le.trans_lt (by linarith [B.pos])) B.η_pos.le (by decide)) B.k_pos

theorem twice_ρ : 2 * B.ρ < B.ζ := by
  have he : Real.exp (-B.H*T) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.H_pos.le) B.hT.le)
  have hz : 0 < B.ζ := mul_pos (B.r_pos _ _) (sq_pos_of_pos B.pos)
  calc
    _ = B.ζ * (Real.exp (-B.H*T) / 8) := by unfold ρ η ζ r; ring
    _ < _ := mul_lt_of_lt_one_right hz (by linarith)

theorem offset (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    |(a x - a (B.γ t)) * (x-B.γ t)| ≤ B.K * (x-B.γ t)^2 := by
  rw [abs_mul,← sq_abs (x-B.γ t),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (B.lip x hx _ (B.inside ht)) (abs_nonneg _)

end Bounds
end BoundaryControl.Proof.Parabolic
