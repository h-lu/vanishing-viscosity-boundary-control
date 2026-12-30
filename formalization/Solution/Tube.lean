module

public import Solution.Travel

/-! Interior reverse transport paths, including degeneration only at a boundary. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof

variable {L T : ℝ} {a : ℝ → ℝ}

structure Tube (L T : ℝ) (a : ℝ → ℝ) where
  γ : ℝ → ℝ
  δ : ℝ
  pos : 0 < δ
  left : ∀ t ∈ Icc 0 T, δ ≤ γ t
  right : ∀ t ∈ Icc 0 T, γ t ≤ L - δ
  ode : ∀ t ∈ Icc 0 T, HasDerivAt γ (-a (γ t)) t

theorem Tube.mem (p : Tube L T a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    p.γ t ∈ Ioo 0 L :=
  ⟨p.pos.trans_le (p.left t ht),(p.right t ht).trans_lt (sub_lt_self _ p.pos)⟩

theorem exists_trim (ht : ENNReal.ofReal T < tau L a / 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ < L - δ ∧ ENNReal.ofReal T <
      (∫⁻ x in Ioo δ (L-δ), (ENNReal.ofReal (p a x))⁻¹) / 2 := by
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  let S := fun n => Ioo (d n) (L-d n)
  have hm : Monotone S := by
    intro i j hij
    have hh : d j ≤ d i := one_div_le_one_div_of_le (by positivity)
      (by gcongr)
    exact Ioo_subset_Ioo hh (sub_le_sub_left hh _)
  have hu : Ioo (0 : ℝ) L = ⋃ n, S n := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.mpr hx.2))
      exact ⟨n,(lt_min_iff.mp hn).1,lt_sub_comm.mp (lt_min_iff.mp hn).2⟩
    · rintro ⟨n,hn⟩
      exact ⟨(hd n).trans hn.1,hn.2.trans (sub_lt_self _ (hd n))⟩
  have eq := ENNReal.lt_div_iff_mul_lt (a := tau L a) (c := ENNReal.ofReal T)
    (b := 2) (by norm_num) (by norm_num)
  rw [eq,tau,dx,hu,setLIntegral_iUnion_of_directed _ hm.directed_le,lt_iSup_iff] at ht
  obtain ⟨n,hn⟩ := ht
  refine ⟨d n,hd n,?_,(ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)).mpr hn⟩
  by_contra! he
  simp [S,Ioo_eq_empty_of_le he] at hn

theorem trim_transit {δ : ℝ} (ha : ContinuousOn a (Icc 0 L))
    (hn : ∀ x ∈ Ioo 0 L, a x ≠ 0) (hδ : 0 < δ) (hl : δ < L-δ)
    (ht : ENNReal.ofReal T < (∫⁻ x in Ioo δ (L-δ), (ENNReal.ofReal (p a x))⁻¹) / 2) :
    T < transit (L-δ-δ) (fun x => a (δ+x)) := by
  have hm (x : ℝ) (hx : x ∈ Icc δ (L-δ)) : x ∈ Ioo 0 L :=
    ⟨hδ.trans_le hx.1, hx.2.trans_lt (sub_lt_self _ hδ)⟩
  have hp (x : ℝ) (hx : x ∈ Icc δ (L-δ)) : 0 < p a x :=
    half_pos (abs_pos.mpr (hn _ (hm x hx)))
  have hi : IntegrableOn (fun x => (p a x)⁻¹) (Ioo δ (L-δ)) :=
    (((cont_p ha).mono (fun x hx => Ioo_subset_Icc_self (hm x hx))).inv₀
      fun x hx => (hp x hx).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have eq : (∫⁻ x in Ioo δ (L-δ), (ENNReal.ofReal (p a x))⁻¹) =
      ENNReal.ofReal (∫ x in Ioo δ (L-δ), (p a x)⁻¹) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (ENNReal.ofReal_inv_of_pos (hp x (Ioo_subset_Icc_self hx))).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (inv_pos.mpr (hp x (Ioo_subset_Icc_self hx))).le
  rw [eq,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hl.le,
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] at ht
  refine (lt_of_not_ge (fun h => ht.not_ge (ENNReal.ofReal_le_ofReal h))).trans_eq ?_
  rw [transit,integral_dx (sub_nonneg.mpr hl.le),
    intervalIntegral.integral_comp_add_left (fun x => |a x|⁻¹) δ,add_zero,
    show δ + (L-δ-δ) = L-δ by ring]
  simp_rw [p,inv_div,div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul]
  ring

end BoundaryControl.Proof

namespace BoundaryControl.Proof

variable {L T : ℝ} {a : ℝ → ℝ}

/-- The strict threshold is compared inside the extended half-line. A zero
in the interior gives the stationary path. Otherwise trim both endpoints
before inverting the travel coordinate. -/
theorem exists_tube (ha : ContinuousOn a (Icc 0 L))
    (ht : ENNReal.ofReal T < tau L a / 2) : Nonempty (Tube L T a) := by
  by_cases hn : ∀ x ∈ Ioo 0 L, a x ≠ 0
  · obtain ⟨δ,hδ,hl,ht'⟩ := exists_trim ht
    let b := fun x => a (δ+x)
    let r := L-δ-δ
    have hr := sub_pos.mpr hl
    have hm : MapsTo (fun x => δ+x) (Icc 0 r) (Ioo 0 L) := by
      intro x hx
      have hh : x ≤ L-δ-δ := hx.2
      exact ⟨add_pos_of_pos_of_nonneg hδ hx.1,by linarith⟩
    have hb : ContinuousOn b (Icc 0 r) :=
      ha.comp (continuous_const.add continuous_id).continuousOn
        (hm.mono_right Ioo_subset_Icc_self)
    have hpos : 0 < m r b := by
      apply (m_nonneg hr hb).lt_of_ne
      intro he
      obtain ⟨x,hx,he⟩ := (m_zero_iff hr hb).mp he.symm
      exact hn _ (hm hx) he
    obtain ⟨g,hg⟩ := exists_travel hr hb ((drift_sign hr hb).mp hpos)
    let X := fun t => Function.invFun g (T-t)
    have hu : T < transit r b := trim_transit ha hn hδ hl ht'
    have hv (t : ℝ) (ht : t ∈ Icc 0 T) : T-t ∈ Icc 0 (transit r b) :=
      ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hu.le⟩
    refine ⟨⟨fun t => δ + X t,δ,hδ,?_,?_,?_⟩⟩
    · exact fun t ht => le_add_of_nonneg_right (hg.inverse hr (hv t ht)).1.1
    · intro t ht
      have hb' : X t ≤ L-δ-δ := (hg.inverse hr (hv t ht)).1.2
      linarith
    · intro t ht
      have hd := ((hg.inverse hr (hv t ht)).2.2.comp t
        ((hasDerivAt_id' t).const_sub T)).const_add δ
      simpa only [mul_neg_one] using! hd
  · push Not at hn
    obtain ⟨x,hx,he⟩ := hn
    exact ⟨⟨fun _ => x, min x (L-x),lt_min hx.1 (sub_pos.mpr hx.2),
      fun _ _ => min_le_left _ _, fun _ _ => le_sub_comm.mpr (min_le_right _ _),
      fun t _ => by simpa only [he,neg_zero] using hasDerivAt_const t x⟩⟩

end BoundaryControl.Proof
