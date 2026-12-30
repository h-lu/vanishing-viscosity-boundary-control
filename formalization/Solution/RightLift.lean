module

public import Solution.ReverseUpper

/-! Testing at the right endpoint by the normalized negative-energy solution. A Wronskian comparison controls its ungauged norm. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K : ℝ}
open HalfLine
variable {u : Modes L a c h} {b : Level L a c h → ℝ}


theorem gauge_flow (H : Medium L a c h) :
    Flow L h (fun t => Q L a c h t - h*c t) (gauge a h) (fun t => h*D L (gauge a h) t) := by
  have hs : Smooth L (gauge a h) := (gauge_smooth H.hL H.ha _).of_le (by simp)
  refine ⟨hs.continuousOn,continuousOn_const.mul (D_cont H.hL hs),fun t ht => ?_,fun t ht => ?_⟩
  · rw [mul_div_cancel_left₀ _ H.hh.ne']
    exact D_at hs ht
  · convert (DD_at hs ht).const_mul h using 1
    rw [div_eq_iff H.hh.ne']
    linarith [gauge_ode H ht]

theorem reaction_small (hc : ContinuousOn c (Icc 0 L)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 L, 0 ≤ 1+h*c x := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have ht : Tendsto (fun h : ℝ => h*M) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0)).mul_const M)
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const zero_lt_one] with h
    (hh : 0 < h) hm t ht
  linarith [mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (hM t ht))) hh.le]

private theorem mono_ratio {u v q f g w : ℝ → ℝ}
    (hh : 0 < h) (hL : 0 < L) (s : Flow L h q u v) (r : Flow L h w f g)
    (he : ∀ t ∈ Icc 0 L, w t ≤ q t) (hf : ∀ t ∈ Icc 0 L, 0 < f t)
    (hu : ∀ t ∈ Icc 0 L, 0 ≤ u t) (hl : u 0 = 0) (hv : v 0 = 1) :
    MonotoneOn (fun t => u t / f t) (Icc 0 L) := by
  let m := fun t => v t*f t-u t*g t
  have hm : ContinuousOn m (Icc 0 L) :=
    (s.vc.mul r.uc).sub (s.uc.mul r.vc)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt m ((q t-w t)*u t*f t/h) t := by
    convert ((s.dv _ ht).mul (r.du _ ht)).sub ((s.du _ ht).mul (r.dv _ ht)) using 1
    ring
  have hmon : MonotoneOn m (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hm
    · rw [interior_Icc]
      exact fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have hx := Ioo_subset_Icc_self ht
    rw [(hd t ht).deriv]
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (he _ hx)) (hu _ hx))
      (hf _ hx).le) hh.le
  have hr (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt (fun t => u t / f t) (m t/h/(f t)^2) t := by
    convert (s.du _ ht).div (r.du _ ht) (hf t (Ioo_subset_Icc_self ht)).ne' using 1
    unfold m
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (s.uc.div r.uc (fun t ht => (hf _ ht).ne')) ?_ ?_
  · rw [interior_Icc]
    exact fun _ ht => (hr _ ht).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t ht
  have h₀ := left_mem_Icc.mpr hL.le
  have h₁ : 0 ≤ m 0 := by simpa [m,hl,hv] using (hf _ h₀).le
  rw [(hr _ ht).deriv]
  exact div_nonneg (div_nonneg (h₁.trans (hmon h₀ (Ioo_subset_Icc_self ht) ht.1.le)) hh.le)
    (sq_nonneg _)

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


def test (x : ℝ) := (G.H.y (-1) x / gauge a h x) / G.H.y (-1) L

theorem test_cont : ContinuousOn G.test (Icc 0 L) :=
  ((G.H.flow (-1)).uc.div (gauge_flow G.H).uc (fun _ _ => Real.exp_ne_zero _)).div_const _

theorem test_le (ha : Negative L a) (hc : ∀ x ∈ Icc 0 L, 0 ≤ 1+h*c x)
    (hx : x ∈ Icc 0 L) : |G.test x| ≤ Real.exp (-P L a/h) := by
  have h₀ := right_mem_Icc.mpr G.B.hL.le
  have hu (t : ℝ) (ht : t ∈ Icc 0 L) : 0 ≤ G.H.y (-1) t :=
    (div_nonneg ht.1 G.hh.le).trans (G.y_lower zero_le_one ht)
  have hmon := mono_ratio G.hh G.B.hL (G.H.flow (-1)) (gauge_flow G.H)
    (fun t ht => by linarith [hc _ ht]) (fun _ _ => Real.exp_pos _) hu
    (G.H.y_zero _) (G.H.vel_zero _)
  have hy := G.y_pos zero_le_one
  have hg : 0 < gauge a h x := Real.exp_pos _
  rw [test,abs_of_nonneg (div_nonneg (div_nonneg (hu _ hx) hg.le) hy.le)]
  apply (div_le_div_of_nonneg_right (hmon hx h₀ hx.2) hy.le).trans_eq
  rw [div_right_comm,div_self hy.ne',gauge,F_negative ha h₀,neg_neg,one_div,← Real.exp_neg,neg_div]

end Gapped

end BoundaryControl.Proof.Spectrum
