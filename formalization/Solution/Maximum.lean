module

public import Solution.Jets
public import Mathlib.Analysis.Calculus.DerivativeTest

/-! A comparison principle with one-sided observations for elapsed-time adjoints. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Parabolic

abbrev Field := ℝ → ℝ → ℝ

variable {L T h t x d e k d' e' k' : ℝ} {a b : ℝ → ℝ} {u v : Field}

structure At (u : Field) (t x d e k : ℝ) : Prop where
  dt : HasDerivAt (fun s => u s x) d t
  dx : HasDerivAt (u t) e x
  dxx : HasDerivAt (deriv (u t)) k x
  near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u t) y

theorem At.sub (hu : At u t x d e k) (hv : At v t x d' e' k') :
    At (u-v) t x (d-d') (e-e') (k-k') := by
  refine ⟨hu.dt.sub hv.dt, hu.dx.sub hv.dx, (hu.dxx.sub hv.dxx).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hu.near,hv.near] with y h₁ h₂
    exact (h₁.hasDerivAt.sub h₂.hasDerivAt).deriv
  · filter_upwards [hu.near,hv.near] with y h₁ h₂ using h₁.sub h₂

theorem At.mul (hu : At u t x d e k) (hv : At v t x d' e' k') :
    At (u*v) t x (d*v t x + u t x*d') (e*v t x + u t x*e')
      ((k*v t x + e*e') + (e*e' + u t x*k')) := by
  refine ⟨hu.dt.mul hv.dt, hu.dx.mul hv.dx, ?_, ?_⟩
  · have H := (hu.dxx.mul hv.dx).add (hu.dx.mul hv.dxx)
    rw [hu.dx.deriv,hv.dx.deriv] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [hu.near,hv.near] with y h₁ h₂
    exact (h₁.hasDerivAt.mul h₂.hasDerivAt).deriv
  · filter_upwards [hu.near,hv.near] with y h₁ h₂ using h₁.mul h₂

theorem At.neg (hu : At u t x d e k) : At (-u) t x (-d) (-e) (-k) := by
  refine ⟨hu.dt.neg,hu.dx.neg,hu.dxx.neg.congr_of_eventuallyEq ?_,?_⟩
  · exact Eventually.of_forall fun y => deriv.neg
  · filter_upwards [hu.near] with y hy using hy.neg

theorem max_second {f : ℝ → ℝ} (hx : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! h
  have hl := isLocalMin_of_deriv_deriv_pos h hx.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hx,hl] with y hu hv using le_antisymm hu hv
  simp only [he.deriv.deriv_eq,deriv_const',lt_self_iff_false] at h

theorem max_time {f : ℝ → ℝ} (ht : 0 < t) (hm : ∀ s ∈ Icc 0 t, f s ≤ f t)
    (hd : HasDerivAt f d t) : 0 ≤ d := by
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Icc_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s hs)) (sub_nonpos.mpr hs.2)

theorem trace_le {f g : ℝ → ℝ} (hL : 0 < L) (he : f 0 = g 0)
    (hfg : ∀ x ∈ Icc 0 L, f x ≤ g x)
    (hf : HasDerivWithinAt f d (Icc 0 L) 0) (hg : HasDerivWithinAt g e (Icc 0 L) 0) :
    d ≤ e := by
  have hs : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 L \ {0}] (0:ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
      filter_upwards [Ioc_mem_nhdsGT hL] with y hy using ⟨Ioc_subset_Icc_self hy,hy.1.ne'⟩))
  apply le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left hs)
    ((hasDerivWithinAt_iff_tendsto_slope.mp hg).mono_left hs)
  filter_upwards [Icc_mem_nhdsGT hL] with y hy
  rw [slope_def_field,slope_def_field,he,sub_zero]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hfg y hy) _) hy.1

def Satisfies (L T : ℝ) (a b : ℝ → ℝ) (h : ℝ) (P : ℝ → Prop) (u : Field) : Prop :=
  ContinuousOn (Function.uncurry u) (box L T) ∧
  ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, ∃ d e k, At u t x d e k ∧
    P (d - h*k - a x * e - b x * u t x)

abbrev Sub (L T : ℝ) (a b : ℝ → ℝ) (h : ℝ) := Satisfies L T a b h (· ≤ 0)
abbrev Super (L T : ℝ) (a b : ℝ → ℝ) (h : ℝ) := Satisfies L T a b h (0 ≤ ·)

end BoundaryControl.Proof.Parabolic

namespace BoundaryControl.Proof.Parabolic

variable {L T h t x d e k d' e' k' : ℝ} {a b : ℝ → ℝ} {u v : Field}

theorem maximum (hh : 0 < h) {M : ℝ} (hb : ∀ x ∈ Ioo 0 L, b x < M)
    (hu : Sub L T a b h u) (h₀ : ∀ x ∈ Icc 0 L, u 0 x ≤ 0)
    (hl : ∀ t ∈ Icc 0 T, u t 0 ≤ 0) (hr : ∀ t ∈ Icc 0 T, u t L ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u t x ≤ 0 := by
  intro s hs y hy
  by_contra! hp
  let W : Plane → ℝ := fun z => Real.exp (-M * z.1) * u z.1 z.2
  have hc : ContinuousOn W (box L T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul hu.1
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show (box L T).Nonempty from ⟨(s,y),hs,hy⟩) hc
  have hp' : 0 < W (t,x) := (mul_pos (Real.exp_pos (-M*s)) hp).trans_le (hw (a := (s,y)) ⟨hs,hy⟩)
  have hpos : 0 < u t x := pos_of_mul_pos_right hp' (Real.exp_pos _).le
  change t ∈ Icc 0 T at ht
  change x ∈ Icc 0 L at hx
  have ht' : 0 < t := ht.1.lt_of_ne (fun he => hpos.not_ge (he ▸ h₀ x hx))
  have hx' : x ∈ Ioo 0 L :=
    ⟨hx.1.lt_of_ne (fun he => hpos.not_ge (he ▸ hl t ht)),
      hx.2.lt_of_ne (fun he => hpos.not_ge (he.symm ▸ hr t ht))⟩
  obtain ⟨d,e,k,hj,hq⟩ := hu.2 t ⟨ht',ht.2⟩ x hx'
  have hmax : IsLocalMax (u t) x := by
    have hmx : IsMaxOn (u t) (Icc 0 L) x := fun y hy =>
      (mul_le_mul_iff_right₀ (Real.exp_pos (-M*t))).mp
        (hw (a := (t,y)) ⟨ht,hy⟩)
    exact hmx.isLocalMax (Icc_mem_nhds hx'.1 hx'.2)
  have hzero := hj.dx.deriv.symm.trans hmax.deriv_eq_zero
  have hneg : k ≤ 0 := hj.dxx.deriv ▸ max_second hmax hj.dx.continuousAt
  have hdt := max_time ht' (f := fun r => W (r,x))
    (fun r hr => hw (a := (r,x)) ⟨⟨hr.1,hr.2.trans ht.2⟩,hx⟩)
    ((((hasDerivAt_id' t).const_mul (-M)).exp).mul hj.dt)
  have hde : M * u t x ≤ d := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (show 0 ≤ Real.exp (-M*t) * (d-M*u t x) by linarith) (Real.exp_pos _))
  rw [hzero,mul_zero] at hq
  linarith [mul_nonpos_of_nonneg_of_nonpos hh.le hneg,
    mul_lt_mul_of_pos_right (hb x hx') hpos]

theorem Sub.sub (hu : Sub L T a b h u) (hv : Super L T a b h v) :
    Sub L T a b h (u-v) := by
  refine ⟨hu.1.sub hv.1, fun t ht x hx => ?_⟩
  obtain ⟨_,_,_,hj,hq⟩ := hu.2 t ht x hx
  obtain ⟨_,_,_,hj',hq'⟩ := hv.2 t ht x hx
  refine ⟨_,_,_,hj.sub hj',?_⟩
  simp only [Pi.sub_apply]
  linarith

theorem compare (hh : 0 < h) {M : ℝ} (hb : ∀ x ∈ Ioo 0 L, b x < M)
    (hu : Sub L T a b h u) (hv : Super L T a b h v)
    (h₀ : ∀ x ∈ Icc 0 L, u 0 x ≤ v 0 x)
    (hl : ∀ t ∈ Icc 0 T, u t 0 ≤ v t 0) (hr : ∀ t ∈ Icc 0 T, u t L ≤ v t L) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u t x ≤ v t x := by
  intro t ht x hx
  exact sub_nonpos.mp (maximum hh hb (hu.sub hv)
    (fun y hy => sub_nonpos.mpr (h₀ y hy))
    (fun s hs => sub_nonpos.mpr (hl s hs))
    (fun s hs => sub_nonpos.mpr (hr s hs)) t ht x hx)

end BoundaryControl.Proof.Parabolic
