module

public import Solution.MovingGaussian

/-! The left Dirichlet factor controls the measured flux. A spatially constant correction handles both endpoints in the lower bound. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Parabolic

variable {L T h t x : ℝ} {a b : ℝ → ℝ}

namespace Bounds

variable (B : Bounds L T a b)

def mask (h : ℝ) : Field := fun _ x => 1 - Real.exp (-B.D*x/h)
def upper (h : ℝ) : Field := B.wave h ((L+1)^2) B.M B.H * B.mask h
def err (h : ℝ) : Field := fun t _ => (B.α+L) * Real.exp (B.M*t - B.cut/h)
def under (h : ℝ) : Field := B.wave h B.α (-B.M) 0 - B.err h

theorem mask_jet (h t x : ℝ) :
    At (B.mask h) t x 0 (B.D/h * Real.exp (-B.D*x/h)) (-(B.D/h)^2 * Real.exp (-B.D*x/h)) := by
  have he (x : ℝ) := (((hasDerivAt_id' x).const_mul (-B.D)).div_const h).exp
  have hd (x : ℝ) : HasDerivAt (B.mask h t) (B.D/h * Real.exp (-B.D*x/h)) x := by
    convert (he x).const_sub 1 using 1
    · rfl
    ring
  refine ⟨hasDerivAt_const _ _,hd x,?_,Eventually.of_forall fun _ => (hd _).differentiableAt⟩
  have hf := ((he x).const_mul (B.D/h)).congr_of_eventuallyEq
    (f₁ := deriv (B.mask h t)) (Eventually.of_forall fun y => (hd y).deriv)
  convert hf using 1
  ring

theorem mask_nonneg (hh : 0 < h) (t : ℝ) (hx : 0 ≤ x) : 0 ≤ B.mask h t x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.d_pos.le) hx) hh.le))

theorem d_ge (hh : 0 < h) (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    0 ≤ B.D - 2*h*B.grad h B.H t x - a x := by
  have hm := mul_le_mul (B.r_le ht.1) (B.distance ht hx) (abs_nonneg _) B.k_pos.le
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (x-B.γ t)) (B.r_pos B.H t).le
  have ha := (le_abs_self _).trans (B.drift x hx)
  rw [show 2*h*B.grad h B.H t x = -4*B.r B.H t*(x-B.γ t) by
    unfold grad; field_simp; ring]
  unfold D
  linarith

theorem upper_super (hh : 0 < h) : Super L T a b h (B.upper h) := by
  refine ⟨(B.wave_cont _ _ _ _).mul (continuous_const.sub
    (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).div_const h))).continuousOn,
    fun t ht x hx => ?_⟩
  let W := B.wave h ((L+1)^2) B.M B.H
  let F := Real.exp (-B.D*x/h)
  have ht' := Ioc_subset_Icc_self ht
  have hx' := Ioo_subset_Icc_self hx
  have hw : 0 ≤ W t x := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  refine ⟨_,_,_,(B.wave_jet h ((L+1)^2) B.M B.H ht' x).mul (B.mask_jet h t x),?_⟩
  have h₁ := mul_nonneg (mul_nonneg hw (B.coeff_ge hh ht' hx')) (B.mask_nonneg hh t hx.1.le)
  have h₂ := mul_nonneg (mul_nonneg hw (show 0 ≤ B.D/h * F from
    mul_nonneg (div_nonneg B.d_pos.le hh.le) (Real.exp_pos _).le)) (B.d_ge hh ht' hx')
  apply le_trans (add_nonneg h₁ h₂)
  apply le_of_eq
  unfold W F upper
  simp only [Pi.mul_apply]
  rw [← B.wave_eq hh]
  field_simp
  ring

theorem err_super (h : ℝ) : Super L T a b h (B.err h) := by
  refine ⟨(continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul continuous_fst).sub continuous_const))).continuousOn,
    fun t ht x hx => ?_⟩
  have hd : HasDerivAt (fun s => B.err h s x) (B.err h t x * B.M) t := by
    convert (((((hasDerivAt_id' t).const_mul B.M).sub_const (B.cut/h)).exp).const_mul
      (B.α+L)) using 1
    · rfl
    unfold err
    ring
  have hj : At (B.err h) t x (B.err h t x * B.M) 0 0 := by
    refine ⟨hd,hasDerivAt_const _ _,?_,Eventually.of_forall fun _ => differentiableAt_const _⟩
    unfold err
    rw [deriv_const']
    exact hasDerivAt_const _ _
  have he : 0 < B.err h t x := mul_pos (add_pos B.α_pos B.hL) (Real.exp_pos _)
  refine ⟨_,_,_,hj,?_⟩
  linarith [mul_lt_mul_of_pos_right (B.big hx) he]

theorem under_sub (hh : 0 < h) : Sub L T a b h (B.under h) :=
  (B.wave_sub hh).sub (B.err_super h)

theorem upper_left (h t : ℝ) : B.upper h t 0 = 0 := by simp [upper,mask]

theorem upper_trace (h t : ℝ) :
    HasDerivAt (B.upper h t) (B.wave h ((L+1)^2) B.M B.H t 0 * (B.D/h)) 0 := by
  have hd := (B.wave_dx h ((L+1)^2) B.M B.H t 0).mul (B.mask_jet h t 0).dx
  simp only [mask, mul_zero,zero_div,Real.exp_zero,mul_one,sub_self,zero_add] at hd
  exact hd

theorem upper_nonneg (hh : 0 < h) (t : ℝ) (hx : 0 ≤ x) :
    0 ≤ B.upper h t x := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (B.mask_nonneg hh t hx)

theorem under_far (hh : 0 < h) (ht : 0 ≤ t) (hx : B.δ/2 ≤ |x-B.γ t|) :
    B.under h t x ≤ 0 := by
  apply sub_nonpos.mpr
  apply mul_le_mul (le_add_of_nonneg_right B.hL.le) _ (Real.exp_pos _).le
    (add_pos B.α_pos B.hL).le
  apply Real.exp_le_exp.mpr
  apply sub_le_sub (mul_le_mul_of_nonneg_right (neg_le_self B.m_pos.le) ht)
  apply div_le_div_of_nonneg_right _ hh.le
  rw [show B.r 0 t = B.K by simp [r], ← sq_abs (x - B.γ t)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos B.pos).le hx _) B.k_pos.le

theorem under_bdry (hh : 0 < h) (ht : t ∈ Icc 0 T) :
    B.under h t 0 ≤ 0 ∧ B.under h t L ≤ 0 := by
  constructor
  · apply B.under_far hh ht.1
    linarith [B.left t ht,B.pos,neg_le_abs (0-B.γ t)]
  · apply B.under_far hh ht.1
    linarith [B.right t ht,B.pos,le_abs_self (L-B.γ t)]

end Bounds
end BoundaryControl.Proof.Parabolic
