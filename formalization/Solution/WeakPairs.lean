module

public import Solution.Jets
public import Solution.Extension

/-! The linear observation relation for a general regular jet. Components are explicitly the L² classes of the residual, the left flux and the initial test. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T h : ℝ} {a b : ℝ → ℝ} {J K : Jet}

def zeroJet : Jet := ⟨0,0,0,0,0⟩
def addJet (J K : Jet) : Jet :=
  ⟨J.u + K.u, J.t + K.t, J.x + K.x, J.xx + K.xx, J.tx + K.tx⟩
def scaleJet (s : ℝ) (J : Jet) : Jet :=
  ⟨s • J.u, s • J.t, s • J.x, s • J.xx, s • J.tx⟩

theorem regular_zero (L T : ℝ) : Regular L T zeroJet :=
  ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
    fun _ _ => hasDerivWithinAt_const _ _ _, fun _ _ => hasDerivWithinAt_const _ _ _,
    fun _ _ => hasDerivWithinAt_const _ _ _, fun _ _ => hasDerivWithinAt_const _ _ _,
    fun _ _ => hasDerivWithinAt_const _ _ _, fun _ _ => ⟨rfl,rfl⟩⟩

theorem Regular.add (hj : Regular L T J) (hk : Regular L T K) :
    Regular L T (addJet J K) := by
  refine ⟨hj.u.add hk.u, hj.t.add hk.t, hj.x.add hk.x, hj.xx.add hk.xx, hj.tx.add hk.tx,
    fun z hz => (hj.dt z hz).add (hk.dt z hz), fun z hz => (hj.dx z hz).add (hk.dx z hz),
    fun z hz => (hj.dxx z hz).add (hk.dxx z hz), fun z hz => (hj.dtx z hz).add (hk.dtx z hz),
    fun z hz => (hj.dxt z hz).add (hk.dxt z hz), fun t ht => ?_⟩
  simp [addJet, (hj.dir t ht).1, (hk.dir t ht).1, (hj.dir t ht).2, (hk.dir t ht).2]

theorem Regular.scale (hj : Regular L T J) (s : ℝ) : Regular L T (scaleJet s J) := by
  refine ⟨continuousOn_const.smul hj.u, continuousOn_const.smul hj.t, continuousOn_const.smul hj.x,
    continuousOn_const.smul hj.xx, continuousOn_const.smul hj.tx,
    fun z hz => (hj.dt z hz).const_mul s, fun z hz => (hj.dx z hz).const_mul s,
    fun z hz => (hj.dxx z hz).const_mul s, fun z hz => (hj.dtx z hz).const_mul s,
    fun z hz => (hj.dxt z hz).const_mul s, fun t ht => ?_⟩
  simp [scaleJet, (hj.dir t ht).1, (hj.dir t ht).2]

def weakPairs (L T h : ℝ) (a b : ℝ → ℝ) (p : Space L T × Data T) (q : Data L) : Prop :=
  ∃ J : Jet, Regular L T J ∧
    p.1 =ᵐ[area L T] residual a b h J ∧ p.2 =ᵐ[dx T] observation h J ∧
    q =ᵐ[dx L] (fun x => J.u (0,x))

theorem weak_linear (L T h : ℝ) (a b : ℝ → ℝ) : LinearPairs (weakPairs L T h a b) := by
  constructor
  · refine ⟨zeroJet, regular_zero L T, ?_, ?_, ?_⟩
    · refine (Lp.coeFn_zero ℝ 2 (area L T)).trans (Eventually.of_forall ?_)
      intro z
      simp [residual, zeroJet]
    · refine (Lp.coeFn_zero ℝ 2 (dx T)).trans (Eventually.of_forall ?_)
      intro t
      simp [observation, zeroJet]
    · exact Lp.coeFn_zero ℝ 2 (dx L)
  · rintro p u q v ⟨J,hj,hp,ho,hq⟩ ⟨K,hk,hu,hk',hv⟩
    refine ⟨addJet J K, hj.add hk, ?_, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add p.1 u.1, hp, hu] with z hz hp' hu'
      change (p.1 + u.1) z = _
      rw [hz, Pi.add_apply, hp', hu']
      simp only [residual, addJet, Pi.add_apply]
      ring
    · filter_upwards [Lp.coeFn_add p.2 u.2, ho, hk'] with t ht ho' hk''
      change (p.2 + u.2) t = _
      rw [ht, Pi.add_apply, ho', hk'']
      simp only [observation, addJet, Pi.add_apply, mul_add]
    · filter_upwards [Lp.coeFn_add q v, hq, hv] with x hx hq' hv'
      rw [hx, Pi.add_apply, hq', hv']
      rfl
  · rintro r p q ⟨J,hj,hp,ho,hq⟩
    refine ⟨scaleJet r J, hj.scale r, ?_, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul r p.1, hp] with z hz hp'
      change (r • p.1) z = _
      rw [hz, Pi.smul_apply, hp']
      simp only [residual, scaleJet, Pi.smul_apply, smul_eq_mul]
      ring
    · filter_upwards [Lp.coeFn_smul r p.2, ho] with t ht ho'
      change (r • p.2) t = _
      rw [ht, Pi.smul_apply, ho']
      simp only [observation, scaleJet, Pi.smul_apply, smul_eq_mul]
      ring
    · filter_upwards [Lp.coeFn_smul r q, hq] with x hx hq'
      rw [hx, Pi.smul_apply, hq']
      rfl

theorem weak_witness (hL : 0 < L) (hT : 0 < T) (ha : ContinuousOn a (Icc 0 L))
    (hb : ContinuousOn b (Icc 0 L)) (hj : Regular L T J) (h : ℝ) :
    ∃ (p : Space L T × Data T) (q : Data L),
      p.1 =ᵐ[area L T] residual a b h J ∧ p.2 =ᵐ[dx T] observation h J ∧
      q =ᵐ[dx L] (fun x => J.u (0,x)) := by
  have h₁ := memLp_area (hj.res_cont (h := h) ha hb)
  have h₂ := memLp_dx (hj.obs_cont (h := h) hL)
  have h₃ := memLp_dx (space_cont hj.u (left_mem_Icc.mpr hT.le))
  exact ⟨(h₁.toLp _, h₂.toLp _), h₃.toLp _, h₁.coeFn_toLp, h₂.coeFn_toLp, h₃.coeFn_toLp⟩

theorem weak_from_pairing {c : ℝ → ℝ} {y₀ : Data L} {f : Data T} {y : Space L T}
    (hL : 0 < L) (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContinuousOn c (Icc 0 L))
    (he : ∀ p q, weakPairs L T h a (lower L a c) p q →
      inner ℝ y p.1 + inner ℝ f p.2 + inner ℝ y₀ q = 0) :
    WeakNullTrajectory L a c h T y₀ f y := by
  intro ψ hψ hb
  have hr := regular_jets hL hT hψ hb
  obtain ⟨p,q,hp,ho,hq⟩ := weak_witness hL hT ha.continuousOn (lower_cont hL ha hc) hr h
  have hw := he p q ⟨_,hr,hp,ho,hq⟩
  have h₁ := pairing y p.1 (hp.trans (hr.operator ha).symm)
  have h₂ := pairing y₀ q hq
  have h₃ : inner ℝ f p.2 = ∫ t, h * f t *
      derivWithin (fun x => ψ (t,x)) (Icc 0 L) 0 ∂dx T := by
    rw [pairing f p.2 ho]
    apply integral_congr_ae
    filter_upwards [ae_Icc T] with t ht
    change f t * (h * (jets L T ψ).x (t,0)) = _
    rw [← hr.trace hL ht]
    dsimp only [jets]
    ring
  rw [h₁, h₃, h₂, add_right_comm] at hw
  exact hw

end BoundaryControl.Proof
