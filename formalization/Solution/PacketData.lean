module

public import Solution.Barriers
public import Solution.Approximation

/-! The finite initial packet sits between the barriers even at the controlled endpoint. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Parabolic

variable {L T h t x : ℝ} {a b : ℝ → ℝ}

namespace Bounds

variable (B : Bounds L T a b)

def shape (h x : ℝ) := Real.exp (0 - B.K * (x-B.γ 0)^2 / h)
def tol (h : ℝ) := Real.exp (0 - B.K * L^2 / h)
def tail (h : ℝ) := Real.exp (0 - B.cut/h)
def target (h x : ℝ) := x * (L-x) * B.shape h x

theorem tol_le (hh : 0 < h) (hx : x ∈ Icc 0 L) : B.tol h ≤ B.shape h x :=
  Real.exp_le_exp.mpr (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((B.distance B.at_zero hx).trans (le_abs_self _)))
      B.k_pos.le) hh.le) 0)

theorem tol_tail (hh : 0 < h) : B.tol h ≤ B.tail h :=
  Real.exp_le_exp.mpr (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos B.pos).le
      (show B.δ/2 ≤ L by linarith [B.δ_le,B.hL]) _) B.k_pos.le) hh.le) 0)

theorem mask_le (hh : 0 < h) (hh' : h ≤ 1) (hx : x ∈ Icc 0 L) :
    x ≤ (L+1) * B.mask h 0 x := by
  have he : x + 1 ≤ Real.exp (B.D*x/h) := by
    apply le_trans _ (Real.add_one_le_exp _)
    apply add_le_add_left
    exact (le_div_iff₀ hh).mpr
      ((mul_le_of_le_one_right hx.1 hh').trans (le_mul_of_one_le_left hx.1 B.d_one))
  have hl : 0 < L+1 := by linarith [B.hL]
  have hx' : 0 < x+1 := by linarith [hx.1]
  unfold mask
  rw [neg_mul,neg_div,Real.exp_neg]
  calc
    _ = (x+1)*(1-(x+1)⁻¹) := by field_simp; ring
    _ ≤ _ := mul_le_mul (by linarith [hx.2])
      (sub_le_sub_left (inv_anti₀ hx' he) _)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [hx.1]))) hl.le

theorem target_lower (hh : 0 < h) (hx : x ∈ Icc 0 L) :
    B.under h 0 x ≤ B.target h x - x * B.tol h := by
  have hs : 0 < B.shape h x := Real.exp_pos _
  have he : 0 ≤ B.tail h := (Real.exp_pos _).le
  have h₁ : x * B.tol h ≤ L * B.tail h :=
    mul_le_mul hx.2 (B.tol_tail hh) (Real.exp_pos _).le B.hL.le
  have h₂ : B.α * B.shape h x ≤ B.target h x + B.α * B.tail h := by
    rcases le_total |x-B.γ 0| (B.δ/2) with hq|hq
    · have hl : B.δ/2 ≤ x := by linarith [B.left 0 B.at_zero,(abs_le.mp hq).1]
      have hr : B.δ/2 ≤ L-x := by linarith [B.right 0 B.at_zero,(abs_le.mp hq).2]
      apply le_add_of_le_of_nonneg _ (mul_nonneg B.α_pos.le he)
      apply mul_le_mul_of_nonneg_right _ hs.le
      rw [α,sq]
      exact mul_le_mul hl hr (half_pos B.pos).le hx.1
    · have hlt : B.shape h x ≤ B.tail h := by
        apply Real.exp_le_exp.mpr
        apply sub_le_sub_left
        apply div_le_div_of_nonneg_right _ hh.le
        rw [← sq_abs (x-B.γ 0)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos B.pos).le hq _) B.k_pos.le
      exact le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
        hs.le) (mul_le_mul_of_nonneg_left hlt B.α_pos.le)
  have hu : B.under h 0 x = B.α * B.shape h x - (B.α+L) * B.tail h := by
    simp [under,wave,shape,err,r,tail]
  rw [hu]
  linarith

theorem target_upper (hh : 0 < h) (hh' : h ≤ 1) (hx : x ∈ Icc 0 L) :
    |B.target h x| + x * B.tol h ≤ B.upper h 0 x := by
  have hs : 0 ≤ B.shape h x := (Real.exp_pos _).le
  have hp : 0 ≤ B.target h x := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hs
  rw [abs_of_nonneg hp]
  calc
    _ ≤ x * (L+1) * B.shape h x := by
      unfold target
      nlinarith [mul_le_mul_of_nonneg_left (B.tol_le hh hx) hx.1,
        mul_nonneg (sq_nonneg x) hs]
    _ ≤ ((L+1)*B.mask h 0 x) * (L+1) * B.shape h x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (B.mask_le hh hh' hx)
        (by linarith [B.hL])) hs
    _ = _ := by simp only [upper,wave,r,shape,Pi.mul_apply,mul_zero,Real.exp_zero,mul_one]; ring

theorem data {c : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ u : Modes L a c h, ∀ x ∈ Icc 0 L,
      B.under h 0 x ≤ u.state 0 x ∧ |u.state 0 x| ≤ B.upper h 0 x := by
  have hf : ContDiffOn ℝ 2 (B.target h) (Icc 0 L) :=
    (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).mul
      (contDiffOn_const.sub ((contDiffOn_const.mul
        ((contDiffOn_id.sub contDiffOn_const).pow 2)).div_const h)).exp
  obtain ⟨u,hu⟩ := Dirichlet.approximate B.hL ha hc hh hf
    (by simp [target]) (by simp [target]) (show 0 < B.tol h from Real.exp_pos _)
  refine ⟨u,fun x hx => ⟨(B.target_lower hh hx).trans ?_,?sub⟩⟩
  · linarith [(abs_le.mp (hu x hx)).1]
  · linarith [abs_sub_abs_le_abs_sub (u.state 0 x) (B.target h x),hu x hx,B.target_upper hh hh' hx]

end Bounds
end BoundaryControl.Proof.Parabolic
