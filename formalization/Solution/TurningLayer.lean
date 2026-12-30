module

public import Solution.AdiabaticGrowth

/-! A simple turning point in coordinates with unit slope and unit length scale. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


/-- The left half of the scaled interval is forbidden. The sign of both
components there is fixed by normalization at the Dirichlet edge. -/
structure Layer (M : ℝ) where
  l : ℝ
  r : ℝ
  q : ℝ → ℝ
  w : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  one : 1 ≤ M
  lp : 0 < l
  rp : 0 < r
  qc : ContinuousOn q (Icc (-l) r)
  wc : ContinuousOn w (Icc (-l) r)
  uc : ContinuousOn u (Icc (-l) r)
  vc : ContinuousOn v (Icc (-l) r)
  dq : ∀ t ∈ Ioo (-l) r, HasDerivAt q (w t) t
  dw : ∀ t ∈ Ioo (-l) r, ∃ f, HasDerivAt w f t ∧ |f| *(l+r) ≤ M
  du : ∀ t ∈ Ioo (-l) r, HasDerivAt u (v t) t
  dv : ∀ t ∈ Ioo (-l) r, HasDerivAt v (q t*u t) t
  center : q 0 = 0
  slope : w 0 = -1
  low : ∀ t ∈ Icc (-l) r, |t| ≤ M * |q t|
  high : ∀ t ∈ Icc (-l) r, |w t| ≤ M
  sign : ∀ t ∈ Icc (-l) r, t*q t ≤ 0
  up : ∀ t ∈ Icc (-l) 0, 0 ≤ u t
  vp : ∀ t ∈ Icc (-l) 0, 0 ≤ v t
  initial : grow (q (-l)) (u (-l)) (v (-l)) = Real.exp (-(∫ t in -l..0, Real.sqrt (q t)))

def layers (M : ℝ) : Filter (Layer M) := comap (fun a => min a.l a.r) atTop

theorem layers_iff {P : Layer M → Prop} :
    (∀ᶠ a in layers M, P a) ↔ ∃ R : ℝ, ∀ a : Layer M, R ≤ a.l → R ≤ a.r → P a := by
  rw [layers,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨R,hR⟩
    exact ⟨R,fun a hl hr => hR _ (le_min hl hr) a rfl⟩
  rintro ⟨R,hR⟩
  refine ⟨R,?_⟩
  rintro _ ht a rfl
  exact hR _ (le_min_iff.mp ht).1 (le_min_iff.mp ht).2

theorem layers_long (M R : ℝ) : ∀ᶠ a in layers M, R ≤ a.l ∧ R ≤ a.r :=
  layers_iff.2 ⟨R,fun _ hl hr => ⟨hl,hr⟩⟩

namespace Layer

variable (a : Layer M)

include a in
theorem mp : 0 < M := zero_lt_one.trans_le a.one

theorem left (ht : t ∈ Icc (-a.l) a.r) (hn : t < 0) : 0 < a.q t := by
  have hp := a.sign t ht
  have hq := (abs_pos.mpr hn.ne).trans_le (a.low t ht)
  rcases lt_trichotomy (a.q t) 0 with h|h|h
  · exact (hp.not_gt (mul_pos_of_neg_of_neg hn h)).elim
  · simp [h] at hq
  exact h

theorem right (ht : t ∈ Icc (-a.l) a.r) (hn : 0 < t) : 0 < -a.q t := by
  have hp := a.sign t ht
  have hq := (abs_pos.mpr hn.ne').trans_le (a.low t ht)
  rcases lt_trichotomy (a.q t) 0 with h|h|h
  · exact neg_pos.mpr h
  · simp [h] at hq
  exact (hp.not_gt (mul_pos hn h)).elim

theorem before (hx : -a.l ≤ x) (hy : y < 0) (h : x ≤ y) :
    Segment x y 1 a.q a.w a.u a.v := by
  have ht := hy.le.trans a.rp.le
  have hi := Icc_subset_Icc hx ht
  have hj := Ioo_subset_Ioo hx ht
  exact ⟨h,a.qc.mono hi,a.wc.mono hi,a.uc.mono hi,a.vc.mono hi,
    fun _ he => a.left (hi he) (he.2.trans_lt hy),fun _ he => a.dq _ (hj he),
    fun _ he => a.du _ (hj he),fun _ he => by rw [one_mul]; exact a.dv _ (hj he)⟩

theorem after (hx : 0 < x) (hy : y ≤ a.r) (h : x ≤ y) :
    Segment x y (-1) (-a.q) (-a.w) a.u a.v := by
  have ht := (neg_nonpos.mpr a.lp.le).trans hx.le
  have hi := Icc_subset_Icc ht hy
  have hj := Ioo_subset_Ioo ht hy
  exact ⟨h,a.qc.neg.mono hi,a.wc.neg.mono hi,a.uc.mono hi,a.vc.mono hi,
    fun _ he => a.right (hi he) (hx.trans_le he.1),fun _ he => (a.dq _ (hj he)).neg,
    fun _ he => a.du _ (hj he),fun _ he => by
      rw [Pi.neg_apply,neg_one_mul,neg_neg]; exact a.dv _ (hj he)⟩

end Layer

end BoundaryControl.Proof.Turning
