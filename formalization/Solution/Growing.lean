module

public import Solution.RealFlow

/-! Growth from a Dirichlet endpoint through a forbidden interval. The proof works directly with two real first-order quantities. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x r t E M K : ℝ} {a c q u v k : ℝ → ℝ}


private theorem growth_mono (hu : ContinuousOn u (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, ∃ r, HasDerivAt u r x ∧ 0 ≤ r) : MonotoneOn u (Icc 0 L) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hu
  · rw [interior_Icc]
    exact fun t ht => (hd _ ht).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨r,hr,h⟩ := hd t ht
    rwa [hr.deriv]

namespace Flow

variable (s : Flow L h q u v) (hh : 0 < h) (hu : u 0 = 0) (hv : v 0 = 1)
  (hq : ∀ x ∈ Icc 0 L, 0 ≤ q x)
include s hh hu hv hq

theorem positive (hx : x ∈ Icc 0 L) : 0 < v x := by
  by_contra! hn
  let W := {t ∈ Icc 0 L | v t ≤ 0}
  have hc : IsCompact W := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le s.vc continuousOn_const) (fun _ h => h.1)
  obtain ⟨r,hr,hm⟩ := hc.exists_isMinOn ⟨x,hx,hn⟩ continuousOn_id
  have hl : 0 ≤ r := hr.1.1
  have hs := s.mono hr.1.2
  have hp : MonotoneOn u (Icc 0 r) := by
    apply growth_mono hs.uc
    intro y hy
    refine ⟨_,hs.du _ hy,div_nonneg ?_ hh.le⟩
    by_contra! h
    exact hy.2.not_ge (hm (show y ∈ W from ⟨⟨hy.1.le,hy.2.le.trans hr.1.2⟩,h.le⟩))
  have hp' : MonotoneOn v (Icc 0 r) := by
    apply growth_mono hs.vc
    intro y hy
    have h₁ : 0 ≤ u y := hu.symm.trans_le
      (hp (left_mem_Icc.mpr hl) (Ioo_subset_Icc_self hy) hy.1.le)
    exact ⟨_,hs.dv _ hy,div_nonneg (mul_nonneg
      (hq y ⟨hy.1.le,hy.2.le.trans hr.1.2⟩) h₁) hh.le⟩
  have hc' := hp' (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl
  linarith [hr.2]

theorem nonneg (hx : x ∈ Icc 0 L) : 0 ≤ u x := by
  have hm := growth_mono s.uc (fun _ ht => ⟨_,s.du _ ht,
    (div_pos (s.positive hh hu hv hq (Ioo_subset_Icc_self ht)) hh).le⟩)
  exact hu.symm.trans_le (hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1)

theorem linear_lower (hx : x ∈ Icc 0 L) : x/h ≤ u x := by
  have hl := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hm := growth_mono s.vc (fun t ht =>
    let ht' := Ioo_subset_Icc_self ht
    ⟨_,s.dv _ ht,div_nonneg (mul_nonneg (hq _ ht') (s.nonneg hh hu hv hq ht')) hh.le⟩)
  have hc : ContinuousOn (fun t => u t - t/h) (Icc 0 L) :=
    s.uc.sub (continuousOn_id.div_const h)
  have hn := growth_mono hc (fun t ht => ⟨_,(s.du _ ht).sub ((hasDerivAt_id' t).div_const h),
    sub_nonneg.mpr (div_le_div_of_nonneg_right
      (hv.symm.trans_le (hm hl (Ioo_subset_Icc_self ht) ht.1.le)) hh.le)⟩)
  simpa [hu,sub_nonneg] using hn hl hx hx.1

theorem cone (hL : 0 < L) (hM : 0 ≤ M) (hb : ∀ t ∈ Icc 0 L, q t ≤ M^2)
    (hx : x ∈ Icc 0 L) : v x ≤ 1+M*u x := by
  let e := fun t => v t-M*u t
  have hc : ContinuousOn e (Icc 0 L) := s.vc.sub (continuousOn_const.mul s.uc)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) :
      ∃ r, HasDerivAt e r t ∧ r ≤ (-M/h)*e t := by
    refine ⟨_,(s.dv _ ht).sub ((s.du _ ht).const_mul M),?_⟩
    have ht' := Ioo_subset_Icc_self ht
    unfold e
    field_simp
    linarith [mul_le_mul_of_nonneg_right (hb t ht') (s.nonneg hh hu hv hq ht')]
  have hi := integral_gronwall hL hc (b := fun _ => -M/h) continuousOn_const hd hx
  simp only [e,hu,hv,mul_zero,sub_zero,one_mul,Dirichlet.prim,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hi
  have h₁ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx.1
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) hh.le))
  linarith


theorem growing (hL : 0 < L) (hK : 0 ≤ K)
    (hk : ContinuousOn k (Icc 0 L))
    (hb : ∀ x ∈ Ioo 0 L, ∃ r, HasDerivAt k r x ∧
      k x ^2 ≤ q x + h*(r + K*k x))
    (hx : x ∈ Icc 0 L) :
    Real.exp ((∫ t in (0:ℝ)..x, k t)/h - x*K) ≤ v x + k x * u x := by
  let e := fun x => -(v x + k x*u x)
  let b := fun x => k x/h - K
  have hc : ContinuousOn e (Icc 0 L) := (s.vc.add (hk.mul s.uc)).neg
  have hbc : ContinuousOn b (Icc 0 L) := (hk.div_const _).sub continuousOn_const
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) :
      ∃ r, HasDerivAt e r t ∧ r ≤ b t * e t := by
    obtain ⟨r,hr,hq'⟩ := hb t ht
    refine ⟨_,((s.dv t ht).add (hr.mul (s.du t ht))).neg,?_⟩
    have ht' := Ioo_subset_Icc_self ht
    have hv' := s.positive hh hu hv hq ht'
    unfold e b
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hq' (s.nonneg hh hu hv hq ht'),
      mul_nonneg (mul_nonneg hh.le hK) hv'.le]
  have hi := integral_gronwall hL hc hbc hd hx
  have he : Dirichlet.prim b x = (∫ t in (0:ℝ)..x, k t)/h - x*K := by
    have hk' : IntervalIntegrable k volume 0 x := (hk.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    rw [Dirichlet.prim]
    unfold b
    rw [intervalIntegral.integral_sub (hk'.div_const h) intervalIntegrable_const,
      intervalIntegral.integral_div,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  simpa only [e,he,hu,hv,mul_zero,add_zero,neg_mul,one_mul,neg_le_neg_iff] using hi

end Flow

end BoundaryControl.Proof.Spectrum
