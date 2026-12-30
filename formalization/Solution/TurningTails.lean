module

public import Solution.TurningControl

/-! Asymptotic normalization on the incoming side and the action estimate on the outgoing side. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}

namespace Layer

variable (a : Layer M)


def amp (t : ℝ) := grow (a.q t) (a.u t) (a.v t)
def mass (t : ℝ) := action (-a.q t) (a.u t) (a.v t)
def output := a.mass a.r
def area (R : ℝ) := ∫ t in -R..0, Real.sqrt (a.q t)

theorem width (ht : t ∈ Icc (-a.l) a.r) : |t| ≤ a.l+a.r := by
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2,a.lp,a.rp]

theorem curved (ht : t ∈ Ioo (-a.l) a.r) :
    ∃ f, HasDerivAt a.w f t ∧ |f| * |t| ≤ M := by
  obtain ⟨f,hf,h⟩ := a.dw _ ht
  exact ⟨_,hf,(mul_le_mul_of_nonneg_left (a.width (Ioo_subset_Icc_self ht))
    (abs_nonneg _)).trans h⟩

theorem incoming (hr : 1 ≤ R) (hs : (M^2)^2/R ≤ 1/2) (hl : R ≤ a.l) :
    Ratio (tailError M R) (Real.exp (-a.area R)) (a.amp (-R)) := by
  have hp := zero_lt_one.trans_le hr
  have h₁ := neg_le_neg hl
  have h₂ := neg_nonpos.mpr hp.le
  have h₃ := h₂.trans a.rp.le
  have S := a.before le_rfl (neg_neg_of_pos hp) h₁
  have C := tail_control (x := -a.l) (y := -R) (q := a.q) (w := a.w) a.one hr hs (by
    intro t ht
    have ht' := Icc_subset_Icc_right h₃ ht
    have hq := S.pos _ ht
    have hb := a.low _ ht'
    rw [abs_of_pos hq] at hb
    exact ⟨by rw [abs_of_nonpos (ht.2.trans h₂)]; linarith [ht.2],hq,hb,a.high _ ht'⟩)
      (fun _ ht => a.curved (Ioo_subset_Ioo_right h₃ ht))
  have he := forbidden S C (fun _ ht => a.up _ (Icc_subset_Icc_right h₂ ht))
    (fun _ ht => a.vp _ (Icc_subset_Icc_right h₂ ht))
  have h₄ := (a.qc.sqrt.mono (Icc_subset_Icc_right h₃)).intervalIntegrable_of_Icc
    (μ := volume) h₁
  have h₅ := (a.qc.sqrt.mono (Icc_subset_Icc h₁ a.rp.le)).intervalIntegrable_of_Icc
    (μ := volume) h₂
  rw [a.initial,← Real.exp_add,← intervalIntegral.integral_add_adjacent_intervals h₄ h₅,
    show ∀ x y : ℝ, -(x+y)+x = -y from fun x y => by ring] at he
  apply he.mono (Real.exp_pos _).le
  · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (a.up _ ⟨h₁,h₂⟩))
      (div_nonneg (a.vp _ ⟨h₁,h₂⟩) (Real.sqrt_nonneg _))
  rw [neg_div_neg_eq,neg_div_neg_eq,tailError]
  linarith [div_pos (loss_pos a.one) a.lp]

theorem outgoing (hr : 1 ≤ R) (hs : (M^2)^2/R ≤ 1/2) (hl : R ≤ a.r) :
    Ratio (tailError M R) (a.mass R) a.output := by
  have hp := zero_lt_one.trans_le hr
  have ht := (neg_nonpos.mpr a.lp.le).trans hp.le
  have S := a.after hp le_rfl hl
  have C := tail_control (x := R) (y := a.r) (q := -a.q) (w := -a.w) a.one hr hs (by
    intro t h
    have ht' := Icc_subset_Icc_left ht h
    have hq : 0 < -a.q t := S.pos _ h
    have hb := a.low _ ht'
    rw [← abs_neg (a.q t),abs_of_pos hq] at hb
    exact ⟨h.1.trans (le_abs_self _),hq,hb,by rw [Pi.neg_apply,abs_neg]; exact a.high _ ht'⟩)
    (by
      intro t h
      obtain ⟨f,hf,hb⟩ := a.curved (Ioo_subset_Ioo_left ht h)
      exact ⟨_,hf.neg,by rwa [abs_neg]⟩)
  have hn (t : ℝ) (h : t ∈ Icc R a.r) : 0 ≤ a.mass t := by
    rw [mass,action_eq (show 0 < -a.q t from S.pos _ h)]
    positivity
  apply (allowed S C).mono (hn _ (left_mem_Icc.mpr hl)) (hn _ (right_mem_Icc.mpr hl))
  rw [neg_div,neg_div,tailError]
  linarith [div_pos (loss_pos a.one) a.rp]

end Layer

end BoundaryControl.Proof.Turning
