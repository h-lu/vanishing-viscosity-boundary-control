module

public import Solution.Coordinates

/-! Real spatial equations on the original and reversed intervals. Both choices use the same scaling of the derivative. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x r t E M K : ℝ} {a c q u v k : ℝ → ℝ}


structure Flow (L h : ℝ) (q u v : ℝ → ℝ) : Prop where
  uc : ContinuousOn u (Icc 0 L)
  vc : ContinuousOn v (Icc 0 L)
  du : ∀ x ∈ Ioo 0 L, HasDerivAt u (v x/h) x
  dv : ∀ x ∈ Ioo 0 L, HasDerivAt v (q x*u x/h) x

theorem Flow.mono (s : Flow L h q u v) (hr : r ≤ L) : Flow r h q u v where
  uc := s.uc.mono (Icc_subset_Icc_right hr)
  vc := s.vc.mono (Icc_subset_Icc_right hr)
  du t ht := s.du t (Ioo_subset_Ioo_right hr ht)
  dv t ht := s.dv t (Ioo_subset_Ioo_right hr ht)

theorem Flow.system (s : Flow L h q u v) :
    System L h q 0 (fun x => ↑(u x)) (fun x => ↑(v x)) where
  fc := Complex.continuous_ofReal.comp_continuousOn s.uc
  gc := Complex.continuous_ofReal.comp_continuousOn s.vc
  df x hx := by
    convert (s.du _ hx).ofReal_comp using 1
    rw [Complex.ofReal_div,div_eq_inv_mul]
  dg x hx := by
    convert (s.dv _ hx).ofReal_comp using 1
    rw [Complex.ofReal_div,Complex.ofReal_mul,sub_zero,div_eq_inv_mul,mul_assoc]

theorem Flow.scale (s : Flow L h q u v) (b : ℝ) :
    Flow L h q (fun x => b*u x) (fun x => b*v x) where
  uc := continuousOn_const.mul s.uc
  vc := continuousOn_const.mul s.vc
  du x hx := by
    rw [mul_div_assoc]
    exact (s.du _ hx).const_mul _
  dv x hx := by
    rw [mul_left_comm,mul_div_assoc]
    exact (s.dv _ hx).const_mul _

theorem rev_mem (hx : x ∈ Icc 0 L) : L-x ∈ Icc 0 L :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem rev_in (hx : x ∈ Ioo 0 L) : L-x ∈ Ioo 0 L :=
  ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩

theorem rev_cont (hu : ContinuousOn u (Icc 0 L)) : ContinuousOn (fun x => u (L-x)) (Icc 0 L) :=
  hu.comp (continuousOn_const.sub continuousOn_id) (fun _ ht => rev_mem ht)

theorem Flow.rev (s : Flow L h q u v) :
    Flow L h (fun t => q (L-t)) (fun t => -u (L-t)) (fun t => v (L-t)) where
  uc := (rev_cont s.uc).neg
  vc := rev_cont s.vc
  du t ht := by
    have he := ((s.du _ (rev_in ht)).comp t ((hasDerivAt_id' t).const_sub L)).neg
    simpa only [mul_neg_one,neg_neg] using! he
  dv t ht := by
    have he := (s.dv _ (rev_in ht)).comp t ((hasDerivAt_id' t).const_sub L)
    simpa only [mul_neg,mul_one,neg_div] using! he

theorem Level.flow (i : Level L a c h) (H : Medium L a c h) :
    Flow L h (fun t => Q L a c h t - i.energy) i.φ (fun t => h * D L i.φ t) where
  uc := i.cont
  vc := continuousOn_const.mul (D_cont H.hL i.smooth)
  du t ht := by rw [mul_div_cancel_left₀ _ H.hh.ne']; exact D_at i.smooth ht
  dv t ht := by
    convert (DD_at i.smooth ht).const_mul h using 1
    rw [div_eq_iff H.hh.ne']
    linarith [mode_ode i.mode ht]

namespace Medium

variable (H : Medium L a c h)

def y (E t : ℝ) := (H.Y (↑E:ℂ) t).re
def vel (E t : ℝ) := (H.U (↑E:ℂ) t).re

theorem y_zero (E : ℝ) : H.y E 0 = 0 := by simp [y,H.Y_zero]
theorem vel_zero (E : ℝ) : H.vel E 0 = 1 := by simp [vel,H.U_zero]

theorem flow (E : ℝ) :
    Flow L h (fun t => Q L a c h t - E) (H.y E) (H.vel E) where
  uc := Complex.continuous_re.comp_continuousOn (H.system E).fc
  vc := Complex.continuous_re.comp_continuousOn (H.system E).gc
  du x hx := by
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((H.system E).df _ hx)
    simpa only [Complex.reCLM_apply,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      vel,div_eq_inv_mul] using! hd
  dv x hx := by
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((H.system E).dg _ hx)
    simpa only [Complex.reCLM_apply,← Complex.ofReal_inv,← Complex.ofReal_sub,
      ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,y,div_eq_inv_mul,mul_assoc] using! hd

theorem y_eq (E : ℝ) (hx : x ∈ Icc 0 L) : (↑(H.y E x):ℂ) = H.Y E x := by
  have hs : System L h (Q L a c h) E (fun x => ↑(H.y E x)) (fun x => ↑(H.vel E x)) := by
    have s := (H.flow E).system
    refine ⟨s.fc,s.gc,s.df,fun t ht => ?_⟩
    have hd := s.dg t ht
    simpa only [Complex.ofReal_sub,sub_zero] using hd
  have he := (hs.sub_mul (H.system E) 1).zero H.hL H.hh H.cont
    (by simp [H.Y_zero,H.y_zero]) (by simp [H.U_zero,H.vel_zero]) hx
  simpa using (sub_eq_zero.mp he.1)

end Medium

end BoundaryControl.Proof.Spectrum
