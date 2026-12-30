module

public import Solution.PacketBounds

/-! Moving Gaussian subsolutions and supersolutions. The width may vary in time. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Parabolic

variable {L T h t x : ℝ} {a b : ℝ → ℝ}

namespace Bounds

variable (B : Bounds L T a b)

def wave (h A s β : ℝ) : Field := fun t x =>
  A * Real.exp (s*t - B.r β t * (x-B.γ t)^2 / h)

def speed (h s β t x : ℝ) := s + B.r β t / h *
    (β * (x-B.γ t)^2 - 2 * a (B.γ t) * (x-B.γ t))

def grad (h β t x : ℝ) := -2 * B.r β t * (x-B.γ t) / h

def coeff (h s β t x : ℝ) :=
  s + 2*B.r β t - b x + B.r β t / h *
    ((β - 4 * B.r β t) * (x-B.γ t)^2 + 2 * ((a x - a (B.γ t)) * (x-B.γ t)))

theorem wave_cont (h A s β : ℝ) :
    ContinuousOn (Function.uncurry (B.wave h A s β)) (box L T) := by
  have hγ : ContinuousOn B.γ (Icc 0 T) := fun t ht => (B.ode t ht).continuousAt.continuousWithinAt
  have hr : Continuous (B.r β) := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
    ((continuous_const.mul continuous_fst).continuousOn.sub
      (((hr.comp continuous_fst).continuousOn.mul
        ((continuous_snd.continuousOn.sub (hγ.comp continuous_fst.continuousOn
          (fun _ (hz : _ ∈ box L T) => hz.1))).pow 2)).div_const h)))

theorem wave_dx (h A s β t x : ℝ) :
    HasDerivAt (B.wave h A s β t)
      (B.wave h A s β t x * B.grad h β t x) x := by
  have hd := ((((((hasDerivAt_id' x).sub_const (B.γ t)).pow 2).const_mul
    (B.r β t)).div_const h).const_sub (s*t)).exp.const_mul A
  convert hd using 1
  · rfl
  unfold wave grad
  norm_num
  ring

theorem wave_jet (h A s β : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    At (B.wave h A s β) t x
      (B.wave h A s β t x * B.speed h s β t x)
      (B.wave h A s β t x * B.grad h β t x)
      (B.wave h A s β t x * (B.grad h β t x ^ 2 - 2 * B.r β t / h)) := by
  refine ⟨?_,B.wave_dx h A s β t _,?_,Eventually.of_forall fun y =>
    (B.wave_dx h A s β t y).differentiableAt⟩
  · have hr : HasDerivAt (B.r β) (B.r β t * (-β)) t := by
      convert (((hasDerivAt_id' t).const_mul (-β)).exp.const_mul B.K) using 1
      · rfl
      unfold r
      ring
    have hd := (((hasDerivAt_id' t).const_mul s).sub
      ((hr.mul (((B.ode t ht).const_sub x).pow 2)).div_const h)).exp.const_mul A
    convert hd using 1
    · rfl
    unfold wave speed
    norm_num
    ring
  · have hg : HasDerivAt (B.grad h β t) (-2 * B.r β t / h) x := by
      simpa only [mul_one] using!
        ((((hasDerivAt_id' x).sub_const (B.γ t)).const_mul (-2 * B.r β t)).div_const h)
    have hd := ((B.wave_dx h A s β t x).mul hg).congr_of_eventuallyEq
      (f₁ := deriv (B.wave h A s β t))
      (Eventually.of_forall fun y => (B.wave_dx h A s β t y).deriv)
    convert hd using 1
    ring

theorem wave_eq (hh : 0 < h) (A s β t x : ℝ) :
    let w := B.wave h A s β t x
    w * B.speed h s β t x - h * (w * (B.grad h β t x ^ 2 - 2 * B.r β t / h)) -
      a x * (w * B.grad h β t x) - b x * w = w * B.coeff h s β t x := by
  dsimp only [speed,grad,coeff]
  field_simp
  ring

theorem coeff_le (hh : 0 < h) (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    B.coeff h (-B.M) 0 t x ≤ 0 := by
  have hq := (abs_le.mp (B.offset ht hx)).2
  have hb := (abs_le.mp (B.pot x hx)).1
  unfold coeff M
  rw [show B.r 0 t = B.K by simp [r]]
  apply add_nonpos
  · linarith [B.k_pos]
  · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg B.k_pos.le hh.le)
      (by linarith [mul_nonneg B.k_pos.le (sq_nonneg (x-B.γ t))])

theorem coeff_ge (hh : 0 < h) (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    0 ≤ B.coeff h B.M B.H t x := by
  have hq := (abs_le.mp (B.offset ht hx)).1
  have hb := (abs_le.mp (B.pot x hx)).2
  unfold coeff M
  apply add_nonneg
  · linarith [B.k_pos,B.r_pos B.H t]
  · apply mul_nonneg (div_nonneg (B.r_pos _ _).le hh.le)
    have he : 2 * B.K ≤ B.H - 4 * B.r B.H t := by rw [show B.H = 6*B.K from rfl] at *; linarith [show B.r (6*B.K) t ≤ B.K from B.r_le ht.1]
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (x-B.γ t))]

theorem wave_sub (hh : 0 < h) :
    Sub L T a b h (B.wave h B.α (-B.M) 0) := by
  refine ⟨B.wave_cont _ _ _ _,fun t ht x hx =>
    ⟨_,_,_,B.wave_jet _ _ _ _ (Ioc_subset_Icc_self ht) x,?_⟩⟩
  rw [B.wave_eq hh]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg B.α_pos.le (Real.exp_pos _).le)
    (B.coeff_le hh (Ioc_subset_Icc_self ht) (Ioo_subset_Icc_self hx))

end Bounds
end BoundaryControl.Proof.Parabolic
