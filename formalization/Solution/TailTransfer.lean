module

public import Solution.EdgeTrial

/-! Transfer from the right to a trial point using an energy weight bounded below on that final interval only. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K t r s y : ℝ} {f g : ℝ → ℝ}


def tailWeight (L : ℝ) (a : ℝ → ℝ) (E δ t : ℝ) := V a (L-t) - E + 4*δ

def tailAction (L : ℝ) (a : ℝ → ℝ) (E δ x : ℝ) :=
  ∫ t in x..L, Real.sqrt (V a t - E + 4*δ)

namespace Band

variable (B : Band L a c 0)

def tailLoss (δ : ℝ) := B.N/δ + B.N / Real.sqrt δ
def tailFactor (δ : ℝ) := Real.exp (B.tailLoss δ*L/2)/Real.sqrt δ

theorem tailLoss_pos (hd : 0 < δ) : 0 < B.tailLoss δ :=
  add_pos (div_pos B.npos hd) (div_pos B.npos (Real.sqrt_pos_of_pos hd))

theorem tailFactor_pos (hd : 0 < δ) : 0 < B.tailFactor δ :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos_of_pos hd)

theorem tail_control (hh : 0 < h) (hd : 0 < δ)
    (hi : |R-E| < δ) (hx : L-t ∈ Ioo 0 L) (ht : E-δ/2 ≤ V a (L-t)) :
    ∃ r, HasDerivAt (tailWeight L a E δ) r t ∧
    |r| / tailWeight L a E δ t +
      |tailWeight L a E δ t + (Q L a c h (L-t) - R)| / Real.sqrt (tailWeight L a E δ t)/h ≤
      B.tailLoss δ + 2*Real.sqrt (tailWeight L a E δ t)/h := by
  have h₁ : δ ≤ tailWeight L a E δ t := by unfold tailWeight; linarith
  have h₂ := (((D_at ((V_smooth B.ha).of_le (by simp)) hx).comp t
    ((hasDerivAt_id' t).const_sub L)).sub_const E).add_const (4*δ)
  have hx' := Ioo_subset_Icc_self hx
  refine ⟨_,h₂,speed_bound hh hd B.npos.le h₁ ?_ ?_⟩
  · simpa only [mul_neg_one,abs_neg] using! B.V_bound _ hx'
  rw [mul_assoc 2,← sq,Real.sq_sqrt (hd.le.trans h₁)]
  have hw₁ := mul_le_mul_of_nonneg_left (abs_le.mp (B.W_bound _ hx')).1 hh.le
  have hw₂ := mul_le_mul_of_nonneg_left (abs_le.mp (B.W_bound _ hx')).2 hh.le
  unfold tailWeight Q
  rw [abs_le]
  constructor <;> linarith [(abs_lt.mp hi).1,(abs_lt.mp hi).2]

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


theorem tail_transfer (hd : 0 < δ)
    (i : Level L a c h) (hi : |i.energy-E| < δ) (hx : x ∈ Ioo 0 L)
    (hv : ∀ y ∈ Icc x L, E-δ/2 ≤ V a y) :
    |i.φ x| ≤ G.B.tailFactor δ * Real.exp (tailAction L a E δ x/h) * |i.rightFlux| := by
  have hy := sub_le_self L hx.1.le
  have hc : ContinuousOn (tailWeight L a E δ) (Icc 0 (L-x)) :=
    (((rev_cont (cont_V G.B.ha.continuousOn)).sub continuousOn_const).add
      continuousOn_const).mono (Icc_subset_Icc_right hy)
  have hb (t : ℝ) (ht : t ∈ Icc 0 (L-x)) : (Real.sqrt δ)^2 ≤ tailWeight L a E δ t := by
    rw [Real.sq_sqrt hd.le,tailWeight]
    linarith [hv _ (reverse_tail t ht)]
  have h₀ : -i.φ (L-0) = 0 := by rw [sub_zero,i.right,neg_zero]
  have ht := ((i.flow G.H).rev.mono hy).transfer (sub_pos.mpr hx.2) G.hh h₀
    (Real.sqrt_pos_of_pos hd) (G.B.tailLoss_pos hd).le hc hb hc.sqrt
    (fun t ht => G.B.tail_control G.hh hd hi (rev_in (Ioo_subset_Ioo_right hy ht))
      (hv _ (reverse_tail _ (Ioo_subset_Icc_self ht))))
    (right_mem_Icc.mpr (sub_nonneg.mpr hx.2.le))
  have hi' : (∫ t in (0:ℝ)..L-x, Real.sqrt (tailWeight L a E δ t)) = tailAction L a E δ x := by
    unfold tailWeight tailAction
    rw [intervalIntegral.integral_comp_sub_left (f := fun y => Real.sqrt (V a y-E+4*δ)) L,
      sub_sub_cancel,sub_zero]
  rw [sub_sub_cancel,abs_neg,sub_zero,hi'] at ht
  apply ht.trans
  rw [Band.tailFactor,Level.rightFlux]
  have := G.B.tailLoss_pos hd
  gcongr

theorem tail_lower (hd : 0 < δ)
    (i : Level L a c h) (hi : |i.energy-E| < δ) (hx : x ∈ Ioo 0 L)
    (hv : ∀ y ∈ Icc x L, E-δ/2 ≤ V a y) (hp : h < |i.φ x|) :
    h^2 * Real.exp (-(2*tailAction L a E δ x)/h) ≤ G.B.tailFactor δ ^2 * i.rightFlux^2 := by
  have he := pow_le_pow_left₀ G.hh.le (hp.le.trans (G.tail_transfer hd i hi hx hv)) 2
  rw [mul_pow,mul_pow,sq (Real.exp _),← Real.exp_add,sq_abs] at he
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    show 2*tailAction L a E δ x/h =
      tailAction L a E δ x/h+tailAction L a E δ x/h by ring,mul_right_comm]
  exact he

end Gapped

end BoundaryControl.Proof.Spectrum
