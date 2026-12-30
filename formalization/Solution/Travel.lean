module

public import Solution.Characteristics
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.ProjIcc

/-! Travel time from the inflow endpoint. The signed reciprocal gives a single inverse-flow formula for either orientation. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T s : ℝ} {a c g X : ℝ → ℝ}

/-- A travel coordinate starts at zero on the inflow side. Its extension past
both ends permits differentiation of the inverse at the inflow itself. -/
structure Travel (L : ℝ) (a g : ℝ → ℝ) : Prop where
  deriv : ∀ x ∈ Icc 0 L, HasStrictDerivAt g (a x)⁻¹ x
  ends : (Positive L a ∧ StrictMono g ∧ g 0 = 0 ∧ g L = transit L a) ∨
    (Negative L a ∧ StrictAnti g ∧ g L = 0 ∧ g 0 = transit L a)

theorem exists_travel (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hs : Positive L a ∨ Negative L a) : ∃ g, Travel L a g := by
  let w := IccExtend hL.le (fun x => (a x)⁻¹)
  have hw : Continuous w := continuous_IccExtend_iff.mpr
    ((ha.inv₀ fun _ hx => ne_zero_of_sign hs hx).domRestrict)
  have hw' (x : ℝ) (hx : x ∈ Icc 0 L) : w x = (a x)⁻¹ :=
    IccExtend_of_mem hL.le _ hx
  let J := fun b x : ℝ => ∫ u in b..x, w u
  have hd (b x : ℝ) : HasStrictDerivAt (J b) (w x) x :=
    intervalIntegral.integral_hasStrictDerivAt_right (hw.intervalIntegrable b x)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hd' (b x : ℝ) (hx : x ∈ Icc 0 L) : HasStrictDerivAt (J b) (a x)⁻¹ x := by
    rw [← hw' x hx]
    exact hd b x
  rcases hs with h|h
  · refine ⟨J 0, hd' 0, .inl ⟨h, ?_, by simp [J], ?_⟩⟩
    · apply strictMono_of_deriv_pos
      intro x
      rw [(hd 0 x).hasDerivAt.deriv]
      exact inv_pos.mpr (h _ (projIcc 0 L hL.le x).property)
    · change (∫ u in (0 : ℝ)..L, w u) = _
      rw [← integral_dx hL.le, transit]
      apply integral_congr_ae
      filter_upwards [ae_Icc L] with x hx
      rw [hw' x hx, abs_of_pos (h _ hx)]
  · refine ⟨J L, hd' L, .inr ⟨h, ?_, by simp [J], ?_⟩⟩
    · apply strictAnti_of_deriv_neg
      intro x
      rw [(hd L x).hasDerivAt.deriv]
      exact inv_lt_zero.mpr (h _ (projIcc 0 L hL.le x).property)
    · change (∫ u in L..(0 : ℝ), w u) = _
      rw [intervalIntegral.integral_symm, ← integral_dx hL.le, ← integral_neg, transit]
      apply integral_congr_ae
      filter_upwards [ae_Icc L] with x hx
      rw [hw' x hx, abs_of_neg (h _ hx), inv_neg]

namespace Travel

theorem sign (h : Travel L a g) : Positive L a ∨ Negative L a :=
  h.ends.imp And.left And.left

theorem inj (h : Travel L a g) : Function.Injective g :=
  h.ends.elim (fun p => p.2.1.injective) fun p => p.2.1.injective

theorem cont (h : Travel L a g) : ContinuousOn g (Icc 0 L) :=
  fun x hx => (h.deriv x hx).hasDerivAt.continuousAt.continuousWithinAt

theorem interior (h : Travel L a g) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    g x ∈ Ioo 0 (transit L a) := by
  rcases h.ends with ⟨_, ho, h0, h1⟩ | ⟨_, ho, h0, h1⟩
  · exact ⟨h0 ▸ ho hx.1, h1 ▸ ho hx.2⟩
  · exact ⟨h0 ▸ ho hx.2, h1 ▸ ho hx.1⟩

theorem onto (h : Travel L a g) (hL : 0 < L) :
    Icc 0 (transit L a) ⊆ g '' Icc 0 L := by
  rcases h.ends with ⟨_, _, h0, h1⟩ | ⟨_, _, h0, h1⟩
  · simpa only [h0, h1] using intermediate_value_Icc hL.le h.cont
  · simpa only [h0, h1] using intermediate_value_Icc' hL.le h.cont

theorem inverse (h : Travel L a g) (hL : 0 < L) {u : ℝ} (hu : u ∈ Icc 0 (transit L a)) :
    Function.invFun g u ∈ Icc 0 L ∧ g (Function.invFun g u) = u ∧
    HasDerivAt (Function.invFun g) (a (Function.invFun g u)) u := by
  obtain ⟨x, hx, rfl⟩ := h.onto hL hu
  have he := Function.leftInverse_invFun h.inj
  rw [he x]
  refine ⟨hx, rfl, ?_⟩
  have hd := h.deriv x hx
  have hn := inv_ne_zero (ne_zero_of_sign h.sign hx)
  have hm := hd.map_nhds_eq hn
  have hc : ContinuousAt (Function.invFun g) (g x) := by
    rw [ContinuousAt, ← hm, tendsto_map'_iff, he.comp_eq_id, he x]
    exact tendsto_id
  have he' : ∀ᶠ y in 𝓝 (g x), g (Function.invFun g y) = y := by
    rw [← hm, eventually_map]
    exact Eventually.of_forall fun t => congrArg g (he t)
  have hd' : HasDerivAt g (a x)⁻¹ (Function.invFun g (g x)) := by
    rw [he x]
    exact hd.hasDerivAt
  simpa only [inv_inv] using HasDerivAt.of_local_left_inverse hc hd' hn he'

theorem inverse_interior (h : Travel L a g) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Ioo 0 (transit L a)) : Function.invFun g u ∈ Ioo 0 L := by
  obtain ⟨⟨h0, h1⟩, he, _⟩ := h.inverse hL (Ioo_subset_Icc_self hu)
  have hn (x) (hx : g x = 0 ∨ g x = transit L a) : Function.invFun g u ≠ x := by
    intro he'
    rw [he'] at he
    exact hx.elim (fun h0 => hu.1.ne (h0.symm.trans he))
      fun h1 => hu.2.ne (he.symm.trans h1)
  rcases h.ends with ⟨_, _, hz, he'⟩ | ⟨_, _, hz, he'⟩
  · exact ⟨h0.lt_of_ne (hn 0 (.inl hz)).symm, h1.lt_of_ne (hn L (.inr he'))⟩
  · exact ⟨h0.lt_of_ne (hn 0 (.inr he')).symm, h1.lt_of_ne (hn L (.inl hz))⟩

theorem inverse_lipschitz (h : Travel L a g) (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) :
    ∃ K, LipschitzOnWith K (Function.invFun g) (Icc 0 (transit L a)) := by
  obtain ⟨C, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  refine ⟨C.toNNReal, (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun u => a (Function.invFun g u))
    (fun u hu => (h.inverse hL hu).2.2.hasDerivWithinAt) ?_⟩
  intro u hu
  exact NNReal.coe_le_coe.mp ((hb _ (h.inverse hL hu).1).trans (Real.le_coe_toNNReal _))

/-- Evaluation of the zero input at the actual inflow time works for almost all x. -/
theorem ae_zero (h : Travel L a g) (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hle : transit L a ≤ T) :
    ∀ᵐ x ∂dx L, (0 : Data T) (T - g x) = 0 := by
  obtain ⟨K, hk⟩ := h.inverse_lipschitz hL ha
  let R := fun u x : ℝ => x ∈ Ioo 0 L ∧ u = T - g x
  have hr : ∀ u x v y, R u x → R v y → dist x y ≤ K * dist u v := by
    rintro u x v y ⟨hx, rfl⟩ ⟨hy, rfl⟩
    have he := hk.dist_le_mul (g x) (Ioo_subset_Icc_self (h.interior hx)) (g y)
        (Ioo_subset_Icc_self (h.interior hy))
    rw [Function.leftInverse_invFun h.inj x, Function.leftInverse_invFun h.inj y] at he
    rwa [dist_sub_left]
  have hz : ∀ᵐ t ∂dx T, (0 : Data T) t = 0 := Lp.coeFn_zero ℝ 2 (dx T)
  filter_upwards [ae_transfer (L := L) hz K hr, ae_Ioo L] with x hx hxl
  exact hx _ ⟨sub_pos.mpr ((h.interior hxl).2.trans_le hle),
    sub_lt_self _ (h.interior hxl).1⟩ ⟨hxl, rfl⟩

theorem along (h : Travel L a g) (hst : s < T) (hX : Arc L a s T X) :
    g (X T) - T = g (X s) - s := by
  have hd (t : ℝ) (ht : t ∈ Icc s T) :
      HasDerivWithinAt (fun u => g (X u) - u) 0 (Icc s T) t := by
    have hh := ((h.deriv _ (hX.mem ht)).hasDerivAt.comp_hasDerivWithinAt t
      (hX.ode t ht)).sub (hasDerivAt_id' t).hasDerivWithinAt
    simpa only [inv_mul_cancel₀ (ne_zero_of_sign h.sign (hX.mem ht)), sub_self] using! hh
  apply constant_of_derivWithin_zero (f := fun u => g (X u) - u)
  · exact fun t ht => (hd t ht).differentiableWithinAt
  · exact fun t ht => (hd t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc hst t (Ico_subset_Icc_self ht))
  · exact right_mem_Icc.mpr hst.le

theorem necessary (h : Travel L a g) (hL : 0 < L) (hT : 0 < T)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hn : InviscidNullControllable L a c T) :
    transit L a ≤ T := by
  obtain ⟨_, hk⟩ := ha.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  have hb : ∀ᵐ x ∂dx L, g x ≤ T := by
    filter_upwards [ae_inflow hT hk hn] with x hx
    obtain ⟨s, hs, X, hX, rfl, he⟩ := hx
    have hz : g (X s) = 0 := by
      rcases h.ends with ⟨hp, _, hz, _⟩ | ⟨hn, _, hz, _⟩ <;>
        rcases he with ⟨he, hb⟩ | ⟨he, hb⟩
      · exact (congrArg g he).trans hz
      · exact ((hp _ (right_mem_Icc.mpr hL.le)).not_ge hb.le).elim
      · exact ((hn _ (left_mem_Icc.mpr hL.le)).not_ge hb.le).elim
      · exact (congrArg g he).trans hz
    linarith [hs.1, h.along hs.2 hX]
  have he := extend_le hL h.cont continuousOn_const hb
  rcases h.ends with ⟨_, _, _, ht⟩ | ⟨_, _, _, ht⟩
  · exact ht ▸ he L (right_mem_Icc.mpr hL.le)
  · exact ht ▸ he 0 (left_mem_Icc.mpr hL.le)

/-- Start at the genuine inflow at time T − g(x). Terminal points are
strictly interior, so the entry time is positive even for T = transit. -/
theorem sufficient (h : Travel L a g) (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hle : transit L a ≤ T) : InviscidNullControllable L a c T := by
  intro y₀
  refine ⟨0, ?_⟩
  filter_upwards [ae_Ioo L, h.ae_zero hL ha hle] with x hx hz
  let s := T - g x
  have hg := h.interior hx
  have hs : 0 < s := sub_pos.mpr (hg.2.trans_le hle)
  have hsT : s < T := sub_lt_self _ hg.1
  let X := fun t => Function.invFun g (t-s)
  refine ⟨s, ⟨hs.le, hsT⟩, X, 0, ?_, ?_, ?_, ?_, mul_zero _⟩
  · simp only [X, s, sub_sub_cancel, Function.leftInverse_invFun h.inj x]
  · intro t ht
    have hu : t - s ∈ Icc 0 (transit L a) := by
      exact ⟨sub_nonneg.mpr ht.1, by unfold s; linarith [ht.2, hg.2]⟩
    have hd := (h.inverse hL hu).2.2.comp t ((hasDerivAt_id' t).sub_const s)
    simpa only [mul_one] using! hd.hasDerivWithinAt (s := Icc s T)
  · intro t ht
    exact h.inverse_interior hL ⟨sub_pos.mpr ht.1, by unfold s; linarith [ht.2, hg.2]⟩
  · have hi (r : ℝ) (he : g r = 0) : X s = r := by
      rw [show X s = Function.invFun g (s - s) from rfl, sub_self, ← he,
        Function.leftInverse_invFun h.inj r]
    rcases h.ends with ⟨hp, _, he, _⟩ | ⟨hn, _, he, _⟩
    · exact .inr (.inl ⟨hs, hi 0 he, hp _ (left_mem_Icc.mpr hL.le), hz.symm⟩)
    · exact .inr (.inr ⟨hs, hi L he, hn _ (right_mem_Icc.mpr hL.le), rfl⟩)

end Travel

/-- The inviscid conjunct of Theorem 1.1 in the original characteristic model. -/
theorem inviscid_threshold (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) :
    ∀ T : ℝ, 0 < T →
      (InviscidNullControllable L a c T ↔ tau L a / 2 ≤ ENNReal.ofReal T) := by
  intro T hT
  rcases (m_nonneg hL ha.continuousOn).eq_or_lt with hm | hm
  · rw [tau_top_of_zero hL ha hm.symm, ENNReal.top_div_of_ne_top (by norm_num)]
    exact iff_of_false (inviscid_obstruction hL hT ha hm.symm)
      (not_le.mpr ENNReal.ofReal_lt_top)
  · have hs := (drift_sign hL ha.continuousOn).mp hm
    obtain ⟨g, hg⟩ := exists_travel hL ha.continuousOn hs
    rw [tau_half ha.continuousOn hs, ENNReal.ofReal_le_ofReal_iff hT.le]
    exact ⟨hg.necessary hL hT ha, hg.sufficient hL ha.continuousOn⟩

end BoundaryControl.Proof
