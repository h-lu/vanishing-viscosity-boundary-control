module

public import Solution.InteriorTilt

/-! The lower bound when the time lies inside the range of the limiting slope. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}


namespace Interior

variable (I : Interior L a T ε)

theorem combine (G : Gapped L a c h) (hr : 0 < r) (U : Lift L a c h r)
    (ht : 0 ≤ T) (hh : h ≤ 1) (hb : h ≤ I.b) (hD : h ≤ I.D-I.d)
    (hi : i ∉ S) (hir : i.energy ≤ m L a + 1) (hif : h ≤ i.energy-I.D)
    (he : ∀ j ∈ insert i S, I.D < j.energy)
    (hl : logProduct S I.b+(I.d-I.b)*T ≤ I.q)
    (hu : logProduct S I.D-(I.D-I.d)*I.s ≤ I.q)
    (hc : cost L a c h T ≤ ENNReal.ofReal (Real.exp ((rate L a T-ε)/h))) :
    h^2 * amplitude S I.d ≤ I.coeff r * Real.exp (I.q/h) := by
  have h₀ := G.hh
  have ha := G.B.hL
  have hm := G.B.m_pos
  have hq := I.pos
  have hd := I.dpos
  have hx := sub_pos.mpr I.hs
  have hs := I.dD.trans (he i (Finset.mem_insert_self _ _))
  have hw := hc.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right I.middle.le h₀.le)))
  have hv := integral_upper G hi hr U ht I.hs.le hb I.bd hD he hif hl hu hw
  have hy := integral_lower G hi hd hr (fun j hj => I.dD.trans (he j hj))
  apply hy.trans
  have hp : (i.energy-I.d)*(I.d+h*r) ≤ (m L a+1)*(I.d+r) :=
    mul_le_mul ((sub_le_self _ hd.le).trans hir)
      (add_le_add le_rfl (mul_le_of_le_one_left hr.le hh)) (by positivity) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ I.d+h*r by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (T+(I.s-T)*Real.sqrt L+1)*Real.exp (I.q/h) by positivity)
  have h₃ : h^2 ≤ Real.exp (I.q/h) :=
    (pow_le_one₀ h₀.le hh).trans (Real.one_le_exp_iff.mpr (div_pos hq h₀).le)
  unfold coeff
  linarith only [h₁,h₂,h₃]

theorem lower (B : Band L a c 0) (ht : 0 < T) (I : Interior L a T ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal (Real.exp ((rate L a T-ε)/h)) ≤ cost L a c h T := by
  obtain ⟨r,hr,hU⟩ := lift_small_h B.hL B.ha B.hc B.m_pos
  filter_upwards [self_mem_nhdsWithin,B.eventually_gap,hU,I.prepare B r,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds I.low).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr I.dD)).filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) hg hu hp h₁ hb hD
  obtain ⟨i,S,hi,hir,hif,he,hl,hu',hn⟩ := hp
  obtain ⟨U⟩ := hu
  by_contra! hc
  exact hn.not_ge (I.combine ⟨B,hh,hg⟩ hr U ht.le h₁.le hb.le hD.le hi hir hif he hl hu' hc.le)

end Interior

end BoundaryControl.Proof.Spectrum.Forward
