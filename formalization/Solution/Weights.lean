module

public import Solution.Jets
public import Mathlib.Tactic.GCongr

/-! Choice of the parabolic weight on t < T. The constant time derivative of the linear part makes the initial current negative. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Carleman


def B (L : ℝ) := (L + 1)^2
def grad (L x : ℝ) := L + 1 - x
def phase (L x : ℝ) := 1 + (L+1)*x - x^2/2

/-- All smallness conditions are imposed on a free weight parameter. -/
structure Weight (L T h : ℝ) where
  M : ℝ
  k : ℝ
  hL : 0 < L
  hT : 0 < T
  hh : 0 < h
  hM : 0 < M
  hk : 0 < k
  k_time : k*T ≤ 1
  k_diff : 4*k ≤ h
  k_phase : 2*k^2*B L ≤ h^2
  k_lower : 8*M^2*(k*T) ≤ h^2

variable {L T h U t x : ℝ} {a b : ℝ → ℝ}

theorem B_one (hL : 0 < L) : 1 ≤ B L := by unfold B; nlinarith

theorem grad_le (hL : 0 < L) (hx : x ∈ Icc 0 L) : grad L x ≤ B L := by
  unfold B grad
  nlinarith [hx.1]

theorem grad_one (hx : x ∈ Icc 0 L) : 1 ≤ grad L x := by
  unfold grad
  linarith [hx.2]

theorem phase_one (hx : x ∈ Icc 0 L) : 1 ≤ phase L x := by
  unfold phase
  nlinarith [hx.1, hx.2]

theorem phase_le (hL : 0 < L) (hx : x ∈ Icc 0 L) : phase L x ≤ B L := by
  unfold B phase
  nlinarith [hx.1, hx.2]

theorem grad_deriv (L x : ℝ) : HasDerivAt (grad L) (-1) x :=
  (hasDerivAt_id' x).const_sub _

theorem phase_deriv (L x : ℝ) : HasDerivAt (phase L) (grad L x) x := by
  have hd := (((hasDerivAt_id' x).const_mul (L+1)).const_add 1).sub
    (((hasDerivAt_id' x).pow 2).div_const 2)
  convert hd using 1 <;> try rfl
  simp [grad]

theorem exists_weight (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (ha : ContinuousOn a (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L)) :
    ∃ W : Weight L T h, ∀ x ∈ Icc 0 L, |a x| ≤ W.M ∧ |b x| ≤ W.M := by
  obtain ⟨A, ha'⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  obtain ⟨D, hb'⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  let M := 1 + |A| + |D|
  have h1 : ∀ᶠ k : ℝ in 𝓝[>] 0, k*T < 1 := by
    have hc : Continuous fun k : ℝ => k*T := continuous_id.mul continuous_const
    exact hc.continuousWithinAt (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ k : ℝ in 𝓝[>] 0, 4*k < h := by
    have hc : Continuous fun k : ℝ => 4*k := continuous_const.mul continuous_id
    exact hc.continuousWithinAt (gt_mem_nhds (by simpa using hh))
  have h3 : ∀ᶠ k : ℝ in 𝓝[>] 0, 2*k^2*B L < h^2 := by
    have hc : Continuous fun k : ℝ => 2*k^2*B L :=
      (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
    exact hc.continuousWithinAt (gt_mem_nhds (by simpa using sq_pos_of_pos hh))
  have h4 : ∀ᶠ k : ℝ in 𝓝[>] 0, 8*M^2*(k*T) < h^2 := by
    have hc : Continuous fun k : ℝ => 8*M^2*(k*T) :=
      continuous_const.mul (continuous_id.mul continuous_const)
    exact hc.continuousWithinAt (gt_mem_nhds (by simpa using sq_pos_of_pos hh))
  have h0 : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  obtain ⟨k, hk, h₁, h₂, h₃, h₄⟩ := (h0.and (h1.and (h2.and (h3.and h4)))).exists
  refine ⟨⟨M, k, hL, hT, hh, by unfold M; positivity, hk, h₁.le, h₂.le, h₃.le, h₄.le⟩, ?_⟩
  intro x hx
  change |a x| ≤ M ∧ |b x| ≤ M
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  unfold M
  constructor
  · exact (ha' x hx).trans (by linarith [le_abs_self A, abs_nonneg D])
  · exact (hb' x hx).trans (by linarith [le_abs_self D, abs_nonneg A])

namespace Weight

variable (W : Weight L T h)

def r (t : ℝ) := (W.k * (T-t))⁻¹
def D := 1 + W.r 0 ^ 2 * (h * B L ^ 2 + W.k * B L)
def w (z : Plane) := Real.exp (-W.D*(T-z.1) - W.r z.1 * phase L z.2)
def pot (z : Plane) := h * W.r z.1 ^ 2 * grad L z.2 ^ 2 + W.k * W.r z.1 ^ 2 * phase L z.2 - W.D
def initial := Real.exp (-W.D*T - W.r 0 * B L)

include W in
theorem B_pos : 0 < B L := zero_lt_one.trans_le (B_one W.hL)

theorem D_pos : 0 < W.D := by
  have := W.hh
  have := W.hk
  have := W.B_pos
  unfold D
  positivity

theorem initial_pos : 0 < W.initial := Real.exp_pos _

theorem r_pos (ht : t < T) : 0 < W.r t := inv_pos.mpr (mul_pos W.hk (sub_pos.mpr ht))

theorem r_cancel (ht : t < T) : W.r t * (W.k * (T-t)) = 1 :=
  inv_mul_cancel₀ (mul_pos W.hk (sub_pos.mpr ht)).ne'

theorem r_deriv (ht : t < T) : HasDerivAt W.r (W.k * W.r t ^ 2) t := by
  have hd := (((hasDerivAt_id' t).const_sub T).const_mul W.k).inv
    (mul_pos W.hk (sub_pos.mpr ht)).ne'
  convert hd using 1 <;> try rfl
  simp only [r, mul_neg, neg_neg, mul_one, inv_pow, div_eq_mul_inv]

theorem r_one (ht : t < T) (ht0 : 0 ≤ t) : 1 ≤ W.r t := by
  calc
    _ = W.r t * (W.k * (T-t)) := (W.r_cancel ht).symm
    _ ≤ W.r t * 1 := by
      apply mul_le_mul_of_nonneg_left _ (W.r_pos ht).le
      exact (mul_le_mul_of_nonneg_left (sub_le_self T ht0) W.hk.le).trans W.k_time
    _ = _ := mul_one _

theorem lower_small (ht : t < T) (ht0 : 0 ≤ t) : 8 * W.M^2 ≤ h^2 * W.r t := by
  calc
    _ = 8 * W.M^2 * (W.k * (T-t)) * W.r t := by
      rw [mul_assoc, mul_comm (W.k * (T-t)), W.r_cancel ht, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_self T ht0) W.hk.le)
        (by positivity : (0 : ℝ) ≤ 8 * W.M^2)).trans W.k_lower) (W.r_pos ht).le

theorem w_pos (z : Plane) : 0 < W.w z := Real.exp_pos _

theorem w_bound (ht : t < T) (hx : x ∈ Icc 0 L) : W.w (t,x) ≤ Real.exp (-W.r t) := by
  apply Real.exp_le_exp.mpr
  dsimp only
  linarith [mul_nonneg W.D_pos.le (sub_pos.mpr ht).le,
    mul_le_mul_of_nonneg_left (phase_one hx) (W.r_pos ht).le]

theorem w_one (ht : t < T) (hx : x ∈ Icc 0 L) : W.w (t,x) ≤ 1 :=
  (W.w_bound ht hx).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (W.r_pos ht).le))

theorem rw_one (ht : t < T) (hx : x ∈ Icc 0 L) : W.r t * W.w (t,x) ≤ 1 := by
  calc
    _ ≤ Real.exp (W.r t) * Real.exp (-W.r t) := by
      exact mul_le_mul (by linarith [Real.add_one_le_exp (W.r t)]) (W.w_bound ht hx)
        (W.w_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem rrw_four (ht : t < T) (hx : x ∈ Icc 0 L) : W.r t ^ 2 * W.w (t,x) ≤ 4 := by
  have hr := W.r_pos ht
  have he : W.r t ≤ 2 * Real.exp (W.r t / 2) := by
    linarith [Real.add_one_le_exp (W.r t / 2)]
  calc
    _ ≤ (2 * Real.exp (W.r t / 2))^2 * Real.exp (-W.r t) :=
      mul_le_mul (pow_le_pow_left₀ hr.le he _) (W.w_bound ht hx) (W.w_pos _).le (sq_nonneg _)
    _ = 4 := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero]
      norm_num

theorem initial_lower (hx : x ∈ Icc 0 L) : W.initial ≤ W.w (0,x) := by
  apply Real.exp_le_exp.mpr
  dsimp only
  rw [sub_zero]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (phase_le W.hL hx) (W.r_pos W.hT).le) _

theorem pot_initial (hx : x ∈ Icc 0 L) : W.pot (0,x) ≤ -1 := by
  have hg : 0 ≤ grad L x := zero_le_one.trans (grad_one hx)
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg (grad_le W.hL hx) 2)
    (mul_nonneg W.hh.le (sq_nonneg (W.r 0)))
  have h2 := mul_le_mul_of_nonneg_left (phase_le W.hL hx)
    (mul_nonneg W.hk.le (sq_nonneg (W.r 0)))
  dsimp only [pot, D]
  linarith

theorem pot_lower (t : ℝ) (hx : x ∈ Icc 0 L) : -W.D ≤ W.pot (t,x) := by
  dsimp only [pot]
  have h1 := mul_nonneg (mul_nonneg W.hh.le (sq_nonneg (W.r t))) (sq_nonneg (grad L x))
  have h2 := mul_nonneg (mul_nonneg W.hk.le (sq_nonneg (W.r t))) (zero_le_one.trans (phase_one hx))
  linarith

theorem r_cont (hU : U < T) : ContinuousOn (fun z => W.r z.1) (box L U) :=
  t_cont fun _ ht => (W.r_deriv (ht.2.trans_lt hU)).continuousAt.continuousWithinAt

theorem w_cont (hU : U < T) : ContinuousOn W.w (box L U) := by
  have hc := W.r_cont hU
  unfold w phase
  fun_prop

theorem pot_cont (hU : U < T) : ContinuousOn W.pot (box L U) := by
  have hc := W.r_cont hU
  unfold pot phase grad
  fun_prop

end Weight

end BoundaryControl.Proof.Carleman
