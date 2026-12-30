module

public import Solution.AllowedEdge

/-! Comparison speed on a shifted forbidden interval, including uniform control of the derivative loss. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


variable {b δ t : ℝ}

private theorem offset_algebra {r k N : ℝ} (hd : 0 < δ) (hk : 0 < k)
    (hk' : δ ≤ k^2) (hr : r ≤ N) (hn : 0 ≤ N) :
    0 ≤ r * (-1)/(2*k) + N/(2*δ)*k := by
  field_simp
  linarith [mul_le_mul_of_nonneg_left hr hd.le,mul_le_mul_of_nonneg_left hk' hn]

namespace Band

variable (B : Band L a c 0)

def barrierLoss (δ : ℝ) := B.N/(2*δ)

theorem barrierLoss_pos (hd : 0 < δ) : 0 < B.barrierLoss δ :=
  div_pos B.npos (by positivity)

theorem barrier_q (hh : 0 < h) (hd : 0 < δ) (hs : h*B.N ≤ δ)
    (hx : L-t ∈ Icc 0 L) (ht : E+2*δ ≤ V a (L-t)) :
    barrierSpeed L a E δ t ^2 ≤ Q L a c h (L-t) - E := by
  rw [barrierSpeed,Real.sq_sqrt (by linarith),Q]
  linarith [mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (B.W_bound _ hx)) hh.le]

theorem barrier_control (hh : 0 < h) (hd : 0 < δ) (hs : h*B.N ≤ δ)
    (hx : L-t ∈ Ioo 0 L) (ht : E+2*δ ≤ V a (L-t)) :
    ∃ r, HasDerivAt (barrierSpeed L a E δ) r t ∧
    barrierSpeed L a E δ t ^2 ≤ Q L a c h (L-t) - E +
      h*(r + B.barrierLoss δ*barrierSpeed L a E δ t) := by
  have h₁ : 0 < V a (L-t)-E-δ := by linarith
  have h₂ : δ ≤ barrierSpeed L a E δ t ^2 := by
    rw [barrierSpeed,Real.sq_sqrt h₁.le]
    linarith
  have h₃ := ((D_at ((V_smooth B.ha).of_le (by simp)) hx).comp t
    ((hasDerivAt_id' t).const_sub L))
  refine ⟨_,((h₃.sub_const E).sub_const δ).sqrt h₁.ne',?_⟩
  have hx' := Ioo_subset_Icc_self hx
  exact le_add_of_le_of_nonneg (B.barrier_q hh hd hs hx' ht) (mul_nonneg hh.le
    (offset_algebra hd (Real.sqrt_pos_of_pos h₁) h₂
      ((le_abs_self _).trans (B.V_bound _ hx')) B.npos.le))

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


variable {K : ℝ}

theorem through_barrier (hd : 0 < δ) (hs : h*G.B.N ≤ δ)
    (i : Level L a c h) (he : i.energy+2*δ ∈ Icc (m L a) (V a L))
    (hb : b = lastAllowed L a (i.energy+2*δ)) (hl : b < L) :
    Real.exp (d L a (i.energy+2*δ)/h - L*G.B.barrierLoss δ) ≤
      i.rightFlux⁻¹ * (h * D L i.φ b -
        barrierSpeed L a i.energy δ (L-b) * i.φ b) := by
  have ha := G.B.ha.continuousOn
  have hx : b ∈ Icc 0 L := hb.symm ▸ (allowed_greatest G.B.hL ha he.1).1.1
  have hy := sub_le_self L hx.1
  have hu (t : ℝ) (ht : t ∈ Icc 0 (L-b)) : i.energy+2*δ ≤ V a (L-t) :=
    after_edge G.B.hL ha he (hb ▸ reverse_tail t ht)
  have hq (t : ℝ) (ht : t ∈ Icc 0 (L-b)) : 0 ≤ Q L a c h (L-t)-i.energy :=
    (sq_nonneg _).trans (G.B.barrier_q G.hh hd hs
      (rev_mem (Icc_subset_Icc_right hy ht)) (hu t ht))
  let s := (((i.flow G.H).rev.scale (i.rightFlux⁻¹)).mono hy)
  have h₀ : i.rightFlux⁻¹ * -i.φ (L-0) = 0 := by rw [sub_zero,i.right,neg_zero,mul_zero]
  have h₁ : i.rightFlux⁻¹ * (h*D L i.φ (L-0)) = 1 := by
    rw [sub_zero,← Level.rightFlux,inv_mul_cancel₀ (G.right_ne i)]
  have hg := s.growing G.hh h₀ h₁ hq (sub_pos.mpr hl) (G.B.barrierLoss_pos hd).le
    (barrier_cont (E := i.energy) (δ := δ) ha hx.1) (fun t ht =>
      G.B.barrier_control G.hh hd hs (rev_in (Ioo_subset_Ioo_right hy ht))
        (hu t (Ioo_subset_Icc_self ht)))
    (right_mem_Icc.mpr (sub_nonneg.mpr hl.le))
  rw [sub_sub_cancel] at hg
  have hi := barrier_action G.B.hL ha he.1 hd
  rw [← hb] at hi
  apply (Real.exp_le_exp.mpr (sub_le_sub (div_le_div_of_nonneg_right hi G.hh.le)
    (mul_le_mul_of_nonneg_right hy (G.B.barrierLoss_pos hd).le))).trans
  exact hg.trans_eq (by ring)

end Gapped

end BoundaryControl.Proof.Spectrum
