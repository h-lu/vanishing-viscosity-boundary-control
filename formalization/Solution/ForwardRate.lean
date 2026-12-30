module

public import Solution.Speed

/-! The infimum of the integrated slope minus time times the tilt. All derivatives here are strictly below the spectral edge. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


def objective (L : ℝ) (a : ℝ → ℝ) (T d : ℝ) := phase L a d - T*d
def rate (L : ℝ) (a : ℝ → ℝ) (T : ℝ) :=
  sInf (objective L a T '' Ioo 0 (m L a))

theorem phase_nonneg (hd : 0 ≤ d) : 0 ≤ phase L a d :=
  intervalIntegral.integral_nonneg hd (fun _ _ => speed_nonneg _ _ _)

theorem phase_zero (L : ℝ) (a : ℝ → ℝ) : phase L a 0 = 0 := Dirichlet.prim_zero _

theorem phase_cont (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : 0 < D)
    (hD : D < m L a) : ContinuousOn (phase L a) (Icc 0 D) :=
  Dirichlet.prim_cont hd (integrable_dx (speed_cont hL ha hD))

theorem phase_deriv (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : 0 < D)
    (hD : D < m L a) (hx : x ∈ Ioo 0 D) :
    HasDerivAt (phase L a) (speed L a x) x :=
  (Dirichlet.prim_deriv hd (speed_cont hL ha hD) (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem objective_cont (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : 0 < D)
    (hD : D < m L a) (T : ℝ) : ContinuousOn (objective L a T) (Icc 0 D) :=
  (phase_cont hL ha hd hD).sub (continuousOn_const.mul continuousOn_id)

theorem objective_deriv (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : 0 < D)
    (hD : D < m L a) (hx : x ∈ Ioo 0 D) (T : ℝ) :
    HasDerivAt (objective L a T) (speed L a x - T) x := by
  simpa only [mul_one] using! (phase_deriv hL ha hd hD hx).sub
    ((hasDerivAt_id' x).const_mul T)

theorem decreasing (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : 0 < D)
    (hD : D < m L a) (ht : speed L a D ≤ T) :
    StrictAntiOn (objective L a T) (Icc 0 D) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (objective_cont hL ha hd hD T)
  rw [interior_Icc]
  intro t h
  rw [(objective_deriv hL ha hd hD h T).deriv]
  exact sub_neg.mpr ((speed_lt hL ha h.1.le h.2 hD).trans_le ht)

theorem increasing (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : 0 < d)
    (h₁ : d ≤ D) (hD : D < m L a) (ht : T ≤ speed L a d) :
    StrictMonoOn (objective L a T) (Icc d D) := by
  have h := hd.trans_le h₁
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((objective_cont hL ha h hD T).mono (Icc_subset_Icc_left hd.le))
  rw [interior_Icc]
  intro t ht'
  rw [(objective_deriv hL ha h hD ⟨hd.trans ht'.1,ht'.2⟩ T).deriv]
  exact sub_pos.mpr (ht.trans_lt (speed_lt hL ha hd.le ht'.1 (ht'.2.trans hD)))

theorem rate_le (ht : 0 ≤ T) (hd : d ∈ Ioo 0 (m L a)) :
    rate L a T ≤ objective L a T d := by
  refine csInf_le ⟨-T*m L a,?_⟩ ⟨d,hd,rfl⟩
  rintro _ ⟨t,h,rfl⟩
  unfold objective
  linarith [phase_nonneg (L := L) (a := a) h.1.le,mul_le_mul_of_nonneg_left h.2.le ht]

theorem crossing (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (ht : tauReal L a < T)
    (hD : D ∈ Ioo 0 (m L a)) (hb : T ≤ speed L a D) :
    ∃ d ∈ Ioc 0 D, speed L a d = T := by
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hD.1.le (speed_cont hL ha hD.2)
    (show T ∈ Icc _ _ from ⟨(speed_zero L a).trans_le ht.le,hb⟩)
  exact ⟨d,⟨hd.1.lt_of_ne (fun h => by rw [← h,speed_zero] at he; exact ht.ne he),hd.2⟩,he⟩

theorem choose_tilt (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (ht : tauReal L a < T) (hε : 0 < ε) :
    ∃ d ∈ Ioo 0 (m L a), speed L a d < T ∧ objective L a T d < rate L a T + ε := by
  obtain ⟨_,⟨D,hD,rfl⟩,hr⟩ := exists_lt_of_csInf_lt
    ((nonempty_Ioo.mpr hm).image (objective L a T)) (lt_add_of_pos_right _ hε)
  rcases lt_or_ge (speed L a D) T with h|h
  · exact ⟨D,hD,h,hr⟩
  obtain ⟨d,hd,he⟩ := crossing hL ha ht hD h
  have hs := hd.2.trans_lt hD.2
  have hl := (increasing hL ha hd.1 hd.2 hD.2 he.ge).monotoneOn
    (left_mem_Icc.mpr hd.2) (right_mem_Icc.mpr hd.2) hd.2
  have hc := objective_cont hL ha hd.1 hs T d (right_mem_Icc.mpr hd.1.le)
  have hc' := hc.mono_of_mem_nhdsWithin
    (show Icc 0 d ∈ 𝓝[<] d from Icc_mem_nhdsLT hd.1)
  obtain ⟨t,ht',hp,hq⟩ := ((show ∀ᶠ t in 𝓝[<] d, t < d from self_mem_nhdsWithin).and
    (((eventually_gt_nhds hd.1).filter_mono nhdsWithin_le_nhds).and
      (hc'.tendsto.eventually_lt_const (hl.trans_lt hr)))).exists
  exact ⟨t,⟨hp,ht'.trans hs⟩,(speed_lt hL ha hp.le ht' hs).trans_eq he,hq⟩

theorem rate_neg (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (ht : tauReal L a < T) : rate L a T < 0 := by
  obtain ⟨d,hd,he,_⟩ := choose_tilt hL ha hm ht zero_lt_one
  have ht' := (tauReal_pos hL ha ((drift_sign hL ha).mp hm)).trans ht
  have hy := decreasing hL ha hd.1 hd.2 he.le
    (left_mem_Icc.mpr hd.1.le) (right_mem_Icc.mpr hd.1.le) hd.1
  apply (rate_le ht'.le hd).trans_lt
  simpa only [objective,phase_zero,mul_zero,sub_zero] using hy

end BoundaryControl.Proof.Spectrum.Forward
