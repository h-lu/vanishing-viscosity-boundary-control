module

public import Solution.Growth

/-! Exponential propagation estimate on the same diagonal contour used for the finite spectral product. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x d y R : ℝ} {z : ℂ} {a c : ℝ → ℝ}


theorem Ray.coeff (r : Ray d y z) (hh : 0 < h) (q w : ℝ) :
    ‖(↑(q+(d+y)):ℂ) + (↑(q+h*w)-z)‖ ≤ Real.sqrt (4*q^2+y^2) + h*|w| := by
  have he : ‖(↑(q+(d+y)):ℂ) + (↑q-z)‖ = Real.sqrt (4*q^2+y^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,r.re,zero_add,zero_sub,← sq,neg_sq,← sq_abs z.im,r.im]
    ring
  rw [Complex.ofReal_add q (h*w),show (↑q:ℂ)+↑(h*w)-z = (↑q-z)+↑(h*w) by ring,← add_assoc]
  apply (norm_add_le _ _).trans
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hh]

theorem exists_p_bound (ha : ContinuousOn a (Icc 0 L)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Icc 0 L, p a x ≤ R := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont_p ha)
  refine ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun t ht => ?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (p_nonneg _ _)] using
    (hR t ht).trans (le_max_right 1 R)

namespace Band

variable (B : Band L a c 0)


def beta := B.N / m L a + B.N / κ L a 0
def pref := Real.exp (B.beta*L/2) / κ L a 0
def tempo (h d y R x : ℝ) :=
  B.beta + (2*p a x - d/(60*R) + 31/16*y*corr a y x)/h

theorem beta_pos : 0 < B.beta :=
  add_pos (div_pos B.npos B.m_pos) (div_pos B.npos B.κ_pos)

theorem pref_pos : 0 < B.pref := div_pos (Real.exp_pos _) B.κ_pos

theorem tempo_cont (hy : 0 ≤ y) : ContinuousOn (B.tempo h d y R) (Icc 0 L) :=
  continuousOn_const.add ((((continuousOn_const.mul (cont_p B.ha.continuousOn)).sub
    continuousOn_const).add (continuousOn_const.mul
      (corr_cont B.ha.continuousOn B.m_pos hy))).div_const _)

theorem tempo_bound (hh : 0 < h) (r : Ray d y z) (hd : d ≤ m L a)
    (hx : x ∈ Icc 0 L) (hr : p a x ≤ R) :
    |D L (V a) x| / (V a x + (d+y)) +
      (‖(↑(V a x + (d+y)):ℂ) + (↑(Q L a c h x)-z)‖ / root a (d+y) x)/h ≤
      B.tempo h d y R x := by
  have hd' := r.hd
  have hy := r.hy
  have ht : 0 ≤ d+y := by positivity
  have hm := m_le B.ha.continuousOn hx
  have hv := hm.trans (le_add_of_nonneg_right ht)
  have hp := p_pos ((drift_sign B.hL B.ha.continuousOn).mp B.m_pos) hx
  have hk := B.κ_le ht hx
  have hw := B.κ_pos.trans_le hk
  have h₁ := div_le_div₀ B.npos.le (B.V_bound _ hx) B.m_pos hv
  have h₂ := div_le_div₀ B.npos.le (B.W_bound _ hx) B.κ_pos hk
  have h₃ := propagation_loss hp hd' (hd.trans hm) hy hr
  have h₄ := div_le_div_of_nonneg_right (r.coeff hh (V a x) (W L a c x)) hw.le
  rw [add_div,show (V a x)^2 = (p a x)^4 by unfold V; ring, mul_div_assoc] at h₄
  have h₅ := h₄.trans (add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ hh.le))
  apply (add_le_add h₁ (div_le_div_of_nonneg_right h₅ hh.le)).trans
  rw [tempo,beta,add_div,mul_div_cancel_left₀ _ hh.ne']
  exact le_of_eq (by ring)

theorem energy_bound (hh : 0 < h) (r : Ray d y z) (hd : d ≤ m L a)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ R) (hx : x ∈ Icc 0 L) :
    (κ L a 0 * ‖(B.medium hh).Y z x‖)^2 ≤ Real.exp (Dirichlet.prim (B.tempo h d y R) x) := by
  have ht := add_pos_of_pos_of_nonneg r.hd r.hy
  let k := fun t => V a t + (d+y)
  have hp (t : ℝ) (ht' : t ∈ Icc 0 L) : m L a ≤ k t :=
    (m_le B.ha.continuousOn ht').trans (le_add_of_nonneg_right ht.le)
  have he := ((B.medium hh).system z).energy B.hL hh (k := k)
    ((cont_V B.ha.continuousOn).add continuousOn_const)
    (fun t ht' => B.m_pos.trans_le (hp _ (Ioo_subset_Icc_self ht'))) (B.tempo_cont r.hy)
    (fun t ht' => ⟨_,(D_at ((V_smooth B.ha).of_le (by simp)) ht').add_const (d+y),
      B.tempo_bound hh r hd (Ioo_subset_Icc_self ht') (hr _ (Ioo_subset_Icc_self ht'))⟩) hx
  simp only [spatialEnergy,Medium.Y_zero,Medium.U_zero,norm_zero,norm_one,
    zero_pow (by decide : 2 ≠ 0),one_pow,mul_zero,zero_add,one_mul] at he
  apply le_trans _ he
  apply le_add_of_le_of_nonneg _ (sq_nonneg _)
  rw [mul_pow,κ,Real.sq_sqrt B.low.le,add_zero]
  exact mul_le_mul_of_nonneg_right (hp x hx) (sq_nonneg _)

end Band

end BoundaryControl.Proof.Spectrum
