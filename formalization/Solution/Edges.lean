module

public import Solution.Currents

/-! The four boundary contributions. At the terminal time only a polynomially vanishing error survives the estimate. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Carleman.Weight


variable {L T h U t x N : ℝ} {J : Jet} (W : Weight L T h)

theorem time_initial (J : Jet) (hx : x ∈ Icc 0 L) :
    W.timeFlux (W.weighted J) (0,x) ≤ -(W.initial^2 * J.u (0,x)^2) := by
  have hv : W.initial^2 * J.u (0,x)^2 ≤ (W.weighted J).u (0,x)^2 := by
    dsimp only [weighted]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ W.initial_pos.le (W.initial_lower hx) 2) (sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_right (W.pot_initial hx) (sq_nonneg ((W.weighted J).u (0,x)))
  unfold timeFlux
  linarith [mul_nonneg W.hh.le (sq_nonneg ((W.weighted J).x (0,x)))]

theorem space_trace (J : Jet) (hu : J.u (t,x) = 0) (ht : J.t (t,x) = 0) :
    W.spaceFlux (W.weighted J) (t,x) =
      2 * grad L x * (W.r t * W.w (t,x)^2) * (h * J.x (t,x))^2 := by
  simp only [spaceFlux, weighted, hu, ht]
  ring

theorem space_estimate (hj : Regular L T J) (ht : t ∈ Ico 0 T) :
    -(2 * (L+1) * observation h J t ^ 2) ≤
      W.spaceFlux (W.weighted J) (t,L) - W.spaceFlux (W.weighted J) (t,0) := by
  have ht' := Ico_subset_Icc_self ht
  have hb := hj.dir t ht'
  have hd := hj.zero_time W.hL W.hT ht'
  rw [W.space_trace J hb.2 hd.2, W.space_trace J hb.1 hd.1]
  have hL := W.hL
  have h0 := left_mem_Icc.mpr hL.le
  have hr : 0 ≤ 2 * grad L L * (W.r t * W.w (t,L)^2) * (h * J.x (t,L))^2 := by
    have := W.r_pos ht.2
    have : 0 < grad L L := zero_lt_one.trans_le (grad_one (right_mem_Icc.mpr hL.le))
    positivity
  have hl : W.r t * W.w (t,0)^2 ≤ 1 := by
    rw [sq, ← mul_assoc]
    exact (mul_le_of_le_one_left (W.w_pos _).le (W.rw_one ht.2 h0)).trans (W.w_one ht.2 h0)
  have hl' : 2 * grad L 0 * (W.r t * W.w (t,0)^2) * (h * J.x (t,0))^2 ≤
      2 * (L+1) * observation h J t ^ 2 := by
    unfold grad observation
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hl) (sq_nonneg _)
  linarith

theorem rw_decay (ht : t < T) (hx : x ∈ Icc 0 L) :
    W.r t * W.w (t,x) ≤ 4 * (W.k * (T-t)) := by
  calc
    _ = W.r t ^ 2 * W.w (t,x) * (W.k * (T-t)) := by
      calc
        _ = W.r t * W.w (t,x) * (W.r t * (W.k * (T-t))) := by rw [W.r_cancel ht, mul_one]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (W.rrw_four ht hx) (mul_pos W.hk (sub_pos.mpr ht)).le

def tailBound (N U : ℝ) := 4 * (W.k * (T-U)) * ((1 + B L) * N)
def tailError (N U : ℝ) := (h + W.D) * W.tailBound N U ^ 2

theorem tail_values (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 L)
    (hu : |J.u (t,x)| ≤ N) (hv : |J.x (t,x)| ≤ N) :
    |(W.weighted J).u (t,x)| ≤ W.tailBound N t ∧
    |(W.weighted J).x (t,x)| ≤ W.tailBound N t := by
  have hN := (abs_nonneg _).trans hu
  have hB := W.B_pos
  have hr := W.r_one ht.2 ht.1
  have hr0 := W.r_pos ht.2
  have hw := W.w_pos (t,x)
  have hg := zero_lt_one.trans_le (grad_one hx)
  have hbig : |W.logX (t,x)| ≤ W.r t * B L := by
    dsimp only [logX]
    rw [abs_neg, abs_of_pos (mul_pos hr0 hg)]
    exact mul_le_mul_of_nonneg_left (grad_le W.hL hx) hr0.le
  have h1 : N ≤ W.r t * N := le_mul_of_one_le_left hN hr
  have hh : |J.x (t,x) + W.logX (t,x) * J.u (t,x)| ≤ W.r t * ((1+B L)*N) := by
    calc
      _ ≤ |J.x (t,x)| + |W.logX (t,x)| * |J.u (t,x)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ W.r t * N + W.r t * B L * N :=
        add_le_add (hv.trans h1) (mul_le_mul hbig hu (abs_nonneg _) (mul_pos hr0 hB).le)
      _ = _ := by ring
  have aux (v : ℝ) (hv : |v| ≤ W.r t * ((1+B L)*N)) : |W.w (t,x)*v| ≤ W.tailBound N t := by
    rw [abs_mul, abs_of_pos hw]
    calc
      _ ≤ W.w (t,x) * (W.r t * ((1+B L)*N)) := mul_le_mul_of_nonneg_left hv hw.le
      _ = W.r t * W.w (t,x) * ((1+B L)*N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (W.rw_decay ht.2 hx) (by positivity)
  refine ⟨aux _ (hu.trans (h1.trans ?_)), aux _ hh⟩
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hN (by linarith)) hr0.le

theorem time_tail (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 L)
    (hu : |J.u (t,x)| ≤ N) (hv : |J.x (t,x)| ≤ N) :
    -W.tailError N t ≤ W.timeFlux (W.weighted J) (t,x) := by
  obtain ⟨hu', hv'⟩ := W.tail_values ht hx hu hv
  have hs (y : ℝ) (hy : |y| ≤ W.tailBound N t) : y^2 ≤ W.tailBound N t ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  unfold tailError timeFlux
  linarith only [mul_le_mul_of_nonneg_left (hs _ hv') W.hh.le,
    mul_le_mul_of_nonneg_left (hs _ hu') W.D_pos.le,
    mul_le_mul_of_nonneg_right (W.pot_lower t hx) (sq_nonneg ((W.weighted J).u (t,x)))]

theorem tail_limit (N : ℝ) : Tendsto (W.tailError N) (𝓝[<] T) (𝓝 0) := by
  have hc : Continuous (W.tailError N) := by
    unfold tailError tailBound
    fun_prop
  simpa only [tailError, tailBound, sub_self, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    using (hc.continuousWithinAt (x := T) (s := Iio T)).tendsto

end BoundaryControl.Proof.Carleman.Weight
