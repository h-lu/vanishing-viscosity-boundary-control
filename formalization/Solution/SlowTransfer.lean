module

public import Solution.SlowSegment

/-! Endpoint growth comparison and a direct cone estimate for the difference of the two components. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Amplitude

open Spectrum Turning Short Edge Distribution
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

namespace Slow

variable (H : Slow M L h q g) (U : Flow L h q u w)

include H


theorem positive (x) (hx : x ∈ Icc 0 L) : 0 ≤ q x := (H.pos x hx).le

theorem sqrt_deriv (ht : t ∈ Ioo 0 L) :
    ∃ d, HasDerivAt (fun x => Real.sqrt (q x)) d t ∧ |d| ≤ M*Real.sqrt (q t) := by
  have hj := Ioo_subset_Icc_self ht
  have hp := H.pos _ hj
  have hm := zero_lt_one.trans_le H.one
  refine ⟨_,(H.dq _ ht).sqrt hp.ne',?_⟩
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (q t)),div_le_iff₀ (by positivity),
    show M*Real.sqrt (q t)*(2*Real.sqrt (q t)) = 2*M*Real.sqrt (q t)^2 by ring,
    Real.sq_sqrt hp.le]
  linarith only [H.bound t hj, mul_pos hm hp]

include U

theorem transfer (hu : u 0 = 0) (hw : w 0 = 1) :
    Ratio ((4*M^2+16*M^3*L)*h)
      (1/Real.sqrt (Real.sqrt (q 0))*Real.exp ((∫ x, Real.sqrt (q x) ∂dx L)/h))
      (grow (q L) (u L) (w L)) := by
  have hh := H.hh
  have h₁ := forbidden (H.segment U) H.control
    (fun _ ht => U.nonneg hh hu hw H.positive (scale_mem hh ht))
    (fun _ ht => (U.positive hh hu hw H.positive (scale_mem hh ht)).le)
  have ht := intervalIntegral.integral_comp_mul_left (a := 0) (b := L/h)
    (fun x => Real.sqrt (q x)) hh.ne'
  rw [mul_zero,mul_div_cancel₀ L hh.ne',smul_eq_mul,inv_mul_eq_div,
    ← integral_dx H.hl.le] at ht
  rw [ht,mul_zero,mul_zero,mul_div_cancel₀ L hh.ne',hu,hw,show grow (q 0) 0 1 =
    1/Real.sqrt (Real.sqrt (q 0)) by simp [grow,position,velocity]] at h₁
  convert h₁ using 1
  field_simp
  ring

theorem mismatch (hu : u 0 = 0) (hw : w 0 = 1) (hs : |s| = 1) :
    s * (w L - Real.sqrt (q L)*u L) ≤ 1+M*h*u L := by
  let k x := Real.sqrt (q x)
  let e x := s*(w x-k x*u x)-M*h*u x
  have hk : ContinuousOn k (Icc 0 L) := H.qc.sqrt
  have hc : ContinuousOn e (Icc 0 L) :=
    (continuousOn_const.mul (U.vc.sub (hk.mul U.uc))).sub (continuousOn_const.mul U.uc)
  have hm := zero_lt_one.trans_le H.one
  have hh := H.hh
  have hd (t) (ht : t ∈ Ioo 0 L) : ∃ r, HasDerivAt e r t ∧ r ≤ (-k t/h)*e t := by
    obtain ⟨d,hd,hb⟩ := H.sqrt_deriv ht
    refine ⟨_,(((U.dv t ht).sub (hd.mul (U.du _ ht))).const_mul s).sub
      ((U.du _ ht).const_mul (M*h)),?_⟩
    have hj := Ioo_subset_Icc_self ht
    have hx : -(s*d) ≤ M*k t := (neg_le_abs _).trans (by rw [abs_mul,hs,one_mul]; exact hb)
    have hy := U.nonneg hh hu hw H.positive hj
    have hv := U.positive hh hu hw H.positive hj
    have he : k t^2 = q t := Real.sq_sqrt (H.pos _ hj).le
    unfold e
    change s*(q t*u t/h - (d*u t+k t*(w t/h))) - M*h*(w t/h) ≤ _
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg hy hh.le),
      mul_pos (mul_pos hm hv) hh,congrArg (fun v => v*(s*u t)) he]
  have hg := integral_gronwall H.hl hc (b := fun t => -k t/h)
    (hk.neg.div_const h) hd (right_mem_Icc.mpr H.hl.le)
  have hn : Dirichlet.prim (fun t => -k t/h) L ≤ 0 := by
    rw [Dirichlet.prim,intervalIntegral.integral_div,intervalIntegral.integral_neg]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg H.hl.le (fun _ _ => Real.sqrt_nonneg _))) hh.le
  have he : e 0 = s := by simp [e,hu,hw]
  rw [he] at hg
  have hp := hg.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq hs)
    (Real.exp_pos _).le)
  rw [one_mul] at hp
  exact sub_le_iff_le_add.mp (hp.trans (Real.exp_le_one_iff.mpr hn))

end Slow

end BoundaryControl.Proof.Endpoint.Amplitude
