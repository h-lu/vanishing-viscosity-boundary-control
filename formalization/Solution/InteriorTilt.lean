module

public import Solution.PhasePartial

/-! Three tilts around a time inside the range of the slope. The middle integral dominates both tails on the exponential scale. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


variable {b q : ℝ}

structure Interior (L : ℝ) (a : ℝ → ℝ) (T ε : ℝ) where
  s : ℝ
  b : ℝ
  d : ℝ
  D : ℝ
  q : ℝ
  hs : T < s
  low : 0 < b
  bd : b < d
  dD : d < D
  high : D < m L a
  pos : 0 < q
  left : phase L a b+(d-b)*T < q
  right : phase L a D-(D-d)*s < q
  middle : rate L a T - ε < q-d*s
  gap : q < phase L a d

theorem interior_choice (B : Band L a c 0) (ht : tauReal L a < T) (hε : 0 < ε)
    (hR : R ∈ Ioo 0 (m L a)) (hr : T < speed L a R) :
    Nonempty (Interior L a T ε) := by
  have ha := B.ha.continuousOn
  have hm := B.m_pos
  have ht' := (tauReal_pos B.hL ha ((drift_sign B.hL ha).mp hm)).trans ht
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr (lt_add_of_pos_right T (div_pos hε hm)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
  obtain ⟨t,ht₁,ht₂⟩ := exists_between hs
  obtain ⟨b,hb,hb'⟩ := crossing B.hL ha ht hR hr.le
  obtain ⟨d,hd,hd'⟩ := crossing B.hL ha (ht.trans ht₁) hR (ht₂.trans h₁).le
  obtain ⟨D,hD,hD'⟩ := crossing B.hL ha (ht.trans hs) hR h₁.le
  have mono : StrictMonoOn (speed L a) (Icc 0 R) := fun u hu v hv huv =>
    speed_lt B.hL ha hu.1 huv (hv.2.trans_lt hR.2)
  have hbd : b < d := (mono.lt_iff_lt (Ioc_subset_Icc_self hb)
    (Ioc_subset_Icc_self hd)).mp (by rwa [hb',hd'])
  have hdD : d < D := (mono.lt_iff_lt (Ioc_subset_Icc_self hd)
    (Ioc_subset_Icc_self hD)).mp (by rwa [hd',hD'])
  have hd₁ := hd.2.trans_lt hR.2
  have hd₂ := hD.2.trans_lt hR.2
  have hl : phase L a b+(d-b)*T < phase L a d := by
    have h := increasing B.hL ha hb.1 hbd.le hd₁ hb'.ge
      (left_mem_Icc.mpr hbd.le) (right_mem_Icc.mpr hbd.le) hbd
    unfold objective at h
    linarith
  have hu : phase L a D-(D-d)*s < phase L a d := by
    have h := decreasing B.hL ha hD.1 hd₂ hD'.le
      ⟨hd.1.le,hdD.le⟩ (right_mem_Icc.mpr hD.1.le) hdD
    unfold objective at h
    linarith
  have hc : rate L a T - ε + d*s < phase L a d := by
    have hv := rate_le (a := a) (L := L) ht'.le (show d ∈ Ioo 0 (m L a) from ⟨hd.1,hd₁⟩)
    have he := (lt_div_iff₀ hm).mp (show s-T < ε / m L a by linarith)
    unfold objective at hv
    linarith only [hv,he,mul_le_mul_of_nonneg_right hd₁.le (sub_nonneg.mpr hs.le)]
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt (max_lt hl hu)
    (max_lt (phase_pos B.hL ha ⟨hd.1,hd₁⟩) hc))
  simp only [max_lt_iff] at hq
  exact ⟨⟨s,b,d,D,q,hs,hb.1,hbd,hdD,hd₂,hq.2.1,hq.1.1,hq.1.2,by linarith [hq.2.2],hq'⟩⟩

theorem phase_slack (B : Band L a c 0) (hd : d ∈ Ioo 0 (m L a)) (hq : phase L a d < q) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h), logProduct S d ≤ q := by
  filter_upwards [phase_estimates B hd (sub_pos.mpr hq)] with h hh S
  exact (hh.1 S).trans_eq (by ring)

namespace Interior

open scoped Classical

variable (I : Interior L a T ε)

def coeff (r : ℝ) :=
  (m L a+1)*(I.d+r)*(T+(I.s-T)*Real.sqrt L+1) + 1

theorem dpos : 0 < I.d := I.low.trans I.bd
theorem dmem : I.d ∈ Ioo 0 (m L a) := ⟨I.dpos,I.dD.trans I.high⟩

theorem prepare (B : Band L a c 0) (r : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ i : Level L a c h, ∃ S : Finset (Level L a c h),
      i ∉ S ∧ i.energy ≤ m L a + 1 ∧ h ≤ i.energy-I.D ∧
      (∀ j ∈ insert i S, I.D < j.energy) ∧
      logProduct S I.b+(I.d-I.b)*T ≤ I.q ∧ logProduct S I.D-(I.D-I.d)*I.s ≤ I.q ∧
      I.coeff r * Real.exp (I.q/h) < h^2 * amplitude S I.d := by
  obtain ⟨p,hp,hp'⟩ := exists_between I.gap
  obtain ⟨z,hz,hz'⟩ := exists_between I.high
  have hb := phase_slack B (show I.b ∈ Ioo 0 (m L a) from ⟨I.low,I.bd.trans I.dmem.2⟩)
    (show phase L a I.b < I.q-(I.d-I.b)*T by linarith [I.left])
  have hu := phase_slack B (show I.D ∈ Ioo 0 (m L a) from ⟨I.dpos.trans I.dD,I.high⟩)
    (show phase L a I.D < I.q+(I.D-I.d)*I.s by linarith [I.right])
  filter_upwards [self_mem_nhdsWithin,hb,hu,poly_exp_gap hp (I.coeff r) 2,
    edge_pole B zero_lt_one,energy_gap B.hL B.ha B.hc hz',
    (eventually_lt_nhds (sub_pos.mpr hz)).filter_mono nhdsWithin_le_nhds,
    omit_one B I.dmem (sub_pos.mpr hp')] with h (hh : 0 < h) hl hr hgap hi hg hs hw
  obtain ⟨i,hi⟩ := hi
  obtain ⟨S,hS,he⟩ := hw i
  refine ⟨i,S,hS,by linarith [(abs_lt.mp hi).2],by linarith [hg i],
    fun j _ => hz.trans_le (hg j),by linarith [hl S],by linarith [hr S],?_⟩
  exact hgap.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) hh.le)) (sq_nonneg _))

end Interior

end BoundaryControl.Proof.Spectrum.Forward
