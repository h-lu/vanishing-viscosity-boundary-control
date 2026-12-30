module

public import Solution.Residue

/-! A smooth positive comparison drift and the exact spectral shift, with the physical spatial weight kept separate. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}


structure Shift (L : ℝ) (a c b f : ℝ → ℝ) (μ : ℝ) : Prop where
  hL : 0 < L
  ha : ContDiffOn ℝ ∞ a (Icc 0 L)
  hc : ContDiffOn ℝ ∞ c (Icc 0 L)
  hb : ContDiffOn ℝ ∞ b (Icc 0 L)
  hf : ContDiffOn ℝ ∞ f (Icc 0 L)
  hm : 0 ≤ μ
  pos : Positive L a
  hv : ∀ x ∈ Icc 0 L, V a x = V b x + μ
  hw : ∀ x ∈ Icc 0 L, W L a c x = W L b f x

theorem shift_exists (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hm : 0 ≤ μ) (hn : 0 < m L b + μ) :
    ∃ a c, Shift L a c b f μ := by
  let a := fun x => 2 * root b μ x
  let c := fun x => W L b f x + derivWithin a (Icc 0 L) x / 2
  have ha : ContDiffOn ℝ ∞ a (Icc 0 L) := contDiffOn_const.mul (root_smooth hb hn)
  have hc : ContDiffOn ℝ ∞ c (Icc 0 L) := (W_smooth hL hb hf).add
    (((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hL)).mp ha).2.div_const 2)
  have hpos : Positive L a := fun x hx =>
    mul_pos (by norm_num) (root_pos hb.continuousOn hn hx)
  refine ⟨a,c,hL,ha,hc,hb,hf,hm,hpos,fun x hx => ?_,fun x hx => ?_⟩
  · rw [V,p,abs_of_pos (hpos x hx),show a x = 2 * root b μ x from rfl,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      root,Real.sq_sqrt (hn.le.trans (add_le_add_left (m_le hb.continuousOn hx) μ))]
  simp [W,c]

namespace Shift
variable (H : Shift L a c b f μ)
include H

theorem band : Nonempty (Band L a c 0) :=
  exists_band H.hL H.ha H.hc (by
    rw [add_zero]
    exact (drift_sign H.hL H.ha.continuousOn).mpr (Or.inl H.pos))

theorem potential (h : ℝ) (hx : x ∈ Icc 0 L) : Q L a c h x = Q L b f h x + μ := by
  rw [Q,Q,H.hv _ hx,H.hw _ hx]
  ring

theorem drift_eq (hx : x ∈ Icc 0 L) : p a x = root b μ x := by
  rw [root,← H.hv _ hx,V,Real.sqrt_sq (p_nonneg _ _)]

theorem drift_le (hx : x ∈ Icc 0 L) :
    p b x ≤ p a x ∧ p a x ≤ p b x + Real.sqrt μ := by
  have hm := H.hm
  have hv : (p a x)^2 = (p b x)^2 + μ := H.hv _ hx
  have hn := p_nonneg b x
  constructor
  · exact le_of_sq_le_sq (by linarith) (p_nonneg _ _)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [Real.sq_sqrt hm,Real.sqrt_nonneg μ]

theorem minimum : m L a = m L b + μ := by
  obtain ⟨x,hx,he⟩ := m_attained H.hL H.ha.continuousOn
  obtain ⟨y,hy,he'⟩ := m_attained H.hL H.hb.continuousOn
  linarith [H.hv _ hx,H.hv _ hy,m_le H.hb.continuousOn hx,m_le H.ha.continuousOn hy]

end Shift

end BoundaryControl.Proof.Short
