module

public import Solution.Drift
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Reachable points, null sets under transport, and the stagnation obstruction. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T s : ℝ} {a c : ℝ → ℝ} {X Y : ℝ → ℝ} {K : ℝ≥0}

/-- A trajectory is only needed on the indicated closed time interval. -/
structure Arc (L : ℝ) (a : ℝ → ℝ) (s T : ℝ) (X : ℝ → ℝ) : Prop where
  mem : MapsTo X (Icc s T) (Icc 0 L)
  ode : ∀ t ∈ Icc s T, HasDerivWithinAt X (a (X t)) (Icc s T) t

theorem Arc.cont (h : Arc L a s T X) : ContinuousOn X (Icc s T) :=
  fun t ht => (h.ode t ht).continuousWithinAt

theorem Arc.right (h : Arc L a s T X) (t : ℝ) (ht : t ∈ Ico s T) :
    HasDerivWithinAt X (a (X t)) (Ici t) t :=
  (h.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

theorem Arc.separation (h : Arc L a s T X) (g : Arc L a s T Y)
    (ha : LipschitzOnWith K a (Icc 0 L)) (hst : s ≤ T) :
    dist (X T) (Y T) ≤ dist (X s) (Y s) * Real.exp (K * (T-s)) :=
  dist_le_of_trajectories_ODE_of_mem (v := fun _ => a) (s := fun _ => Icc 0 L)
    (fun _ _ => ha) h.cont h.right (fun _ ht => h.mem (Ico_subset_Icc_self ht))
    g.cont g.right (fun _ ht => g.mem (Ico_subset_Icc_self ht))
    le_rfl T (right_mem_Icc.mpr hst)

theorem Arc.reverse (h : Arc L a s T X) :
    Arc L (-a) (-T) (-s) (fun t => X (-t)) := by
  have hh : MapsTo (fun t : ℝ => -t) (Icc (-T) (-s)) (Icc s T) := by
    intro t ht
    exact ⟨le_neg.mpr ht.2, neg_le.mp ht.1⟩
  refine ⟨h.mem.comp hh, fun t ht => ?_⟩
  simpa using! (h.ode (-t) (hh ht)).comp t ((hasDerivAt_id' t).hasDerivWithinAt (s := Icc (-T) (-s))).neg hh

theorem Arc.backward (h : Arc L a s T X) (g : Arc L a s T Y)
    (ha : LipschitzOnWith K a (Icc 0 L)) (hst : s ≤ T) :
    dist (X s) (Y s) ≤ dist (X T) (Y T) * Real.exp (K * (T-s)) := by
  simpa only [neg_neg, neg_sub_neg] using
    h.reverse.separation g.reverse ha.neg (neg_le_neg hst)

/-- A Lipschitz relation sends exceptional starting points to a null set. This
works even if most starts have no admissible trajectory. -/
theorem ae_transfer {r : ℝ} {P : ℝ → Prop} (hp : ∀ᵐ u ∂dx r, P u)
    {R : ℝ → ℝ → Prop} (C : ℝ≥0)
    (hl : ∀ u x v y, R u x → R v y → dist x y ≤ C * dist u v) :
    ∀ᵐ x ∂dx L, ∀ u ∈ Ioo 0 r, R u x → P u := by
  classical
  let S := {u | u ∈ Ioo 0 r ∧ ¬ P u ∧ ∃ x, R u x}
  have hn : volume S = 0 := by
    rw [dx, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hp
    apply measure_mono_null _ hp
    exact fun u (hu : u ∈ S) => ⟨hu.2.1, hu.1⟩
  let F := fun u => if hu : u ∈ S then Classical.choose hu.2.2 else 0
  have hF (u) (hu : u ∈ S) : R u (F u) := by
    simp only [F, dite_eq_left hu]
    exact Classical.choose_spec hu.2.2
  have hLip : LipschitzOnWith C F S :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv => hl u _ v _ (hF u hu) (hF v hv)
  have hi : volume (F '' S) = 0 := by
    have h := hLip.hausdorffMeasure_image_le (zero_le_one' ℝ)
    rw [hausdorffMeasure_real, hn, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  apply ae_restrict_of_ae
  rw [ae_iff]
  apply measure_mono_null _ hi
  intro x hx
  change ¬ (∀ u ∈ Ioo 0 r, R u x → P u) at hx
  push Not at hx
  obtain ⟨u, hu, hux, hpu⟩ := hx
  have hu' : u ∈ S := ⟨hu, hpu, x, hux⟩
  refine ⟨u, hu', dist_le_zero.mp ?_⟩
  simpa using hl u _ u _ (hF u hu') hux

theorem extend_le {f g : ℝ → ℝ} (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L))
    (hg : ContinuousOn g (Icc 0 L)) (he : ∀ᵐ x ∂dx L, f x ≤ g x) :
    ∀ x ∈ Icc 0 L, f x ≤ g x := by
  have he' : (fun x => max (f x) (g x)) =ᵐ[volume.restrict (Icc 0 L)] g := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact he.mono fun _ hx => max_eq_right hx
  intro x hx
  exact max_eq_right_iff.mp (Measure.eqOn_Icc_of_ae_eq volume hL.ne he' (hf.sup hg) hg hx)

private theorem stays {X : ℝ → ℝ} (h : X s ∈ Icc 0 L)
    (hi : ∀ t ∈ Ioc s T, X t ∈ Ioo 0 L) :
    MapsTo X (Icc s T) (Icc 0 L) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact h
  exact Ioo_subset_Icc_self (hi t ⟨hlt, ht.2⟩)

/-- The constant initial datum forces almost every terminal point to be
reachable by a genuine inflow, irrespective of the representative of that datum. -/
theorem ae_inflow (hT : 0 < T) (ha : LipschitzOnWith K a (Icc 0 L))
    (h : InviscidNullControllable L a c T) :
    ∀ᵐ x ∂dx L, ∃ s ∈ Ioo 0 T, ∃ X : ℝ → ℝ, Arc L a s T X ∧ X T = x ∧
      ((X s = 0 ∧ 0 < a 0) ∨ (X s = L ∧ a L < 0)) := by
  let y₀ : Data L := (memLp_const (1 : ℝ)).toLp _
  have hone : ∀ᵐ u ∂dx L, y₀ u = 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  let R := fun u x => ∃ X : ℝ → ℝ, Arc L a 0 T X ∧ X 0 = u ∧ X T = x
  have hp : ∀ᵐ x ∂dx L, ∀ u ∈ Ioo 0 L, R u x → y₀ u = 1 := by
    apply ae_transfer hone ⟨Real.exp (K * T), (Real.exp_pos _).le⟩
    rintro _ _ _ _ ⟨X, hX, rfl, rfl⟩ ⟨Y, hY, rfl, rfl⟩
    rw [mul_comm]
    simpa using! hX.separation hY ha hT.le
  obtain ⟨f, hf⟩ := h y₀
  filter_upwards [hp, hf] with x hx hh
  obtain ⟨s, hs, X, b, hend, hd, hi, hb, he⟩ := hh
  have hb0 := (mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne'
  rcases hb with ⟨rfl, hX, hb⟩ | ⟨hs', hX, h0, _⟩ | ⟨hs', hX, hL, _⟩
  · have hA : Arc L a 0 T X := ⟨stays (Ioo_subset_Icc_self hX) hi, hd⟩
    have h1 := hx (X 0) hX ⟨X, hA, rfl, hend⟩
    exact (zero_ne_one (hb0.symm.trans (hb.trans h1))).elim
  · have hXL : X s ∈ Icc 0 L := by
      rw [hX]
      exact left_mem_Icc.mpr (le_trans (hi T (right_mem_Ioc.mpr hs.2)).1.le
        (hi T (right_mem_Ioc.mpr hs.2)).2.le)
    exact ⟨s, ⟨hs', hs.2⟩, X, ⟨stays hXL hi, hd⟩, hend, .inl ⟨hX, h0⟩⟩
  · have hXL : X s ∈ Icc 0 L := by
      rw [hX]
      exact right_mem_Icc.mpr (le_trans (hi T (right_mem_Ioc.mpr hs.2)).1.le
        (hi T (right_mem_Ioc.mpr hs.2)).2.le)
    exact ⟨s, ⟨hs', hs.2⟩, X, ⟨stays hXL hi, hd⟩, hend, .inr ⟨hX, hL⟩⟩

/-- A stationary point, including one at an endpoint, prevents clearance.
The comparison goes backwards from the terminal time, uniformly in entry time. -/
theorem inviscid_obstruction (hL : 0 < L) (hT : 0 < T)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hm : m L a = 0) :
    ¬InviscidNullControllable L a c T := by
  intro h
  obtain ⟨z, hz, he⟩ := (m_zero_iff hL ha.continuousOn).mp hm
  obtain ⟨K, hk⟩ := ha.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  let δ := fun u : ℝ => if u = z then 1 else dist u z
  have hδ (u) : 0 < δ u := by
    unfold δ
    split
    · exact zero_lt_one
    · exact dist_pos.mpr ‹u ≠ z›
  have hbound : ∀ᵐ x ∂dx L, min (δ 0) (δ L) ≤ dist x z * Real.exp (K * T) := by
    filter_upwards [ae_inflow hT hk h] with x hx
    obtain ⟨s, hs, X, hX, rfl, hd⟩ := hx
    have hstat : Arc L a s T (fun _ => z) := by
      refine ⟨fun _ _ => hz, fun t _ => ?_⟩
      rw [he]
      exact hasDerivWithinAt_const _ _ _
    calc
      _ ≤ dist (X s) z := by
        rcases hd with ⟨h0, hpos⟩ | ⟨hl, hneg⟩
        · have hn : (0 : ℝ) ≠ z := fun e => hpos.ne' (e ▸ he)
          rw [h0]
          simpa only [δ, ite_eq_right hn] using min_le_left (δ 0) (δ L)
        · have hn : L ≠ z := fun e => hneg.ne (e ▸ he)
          rw [hl]
          simpa only [δ, ite_eq_right hn] using min_le_right (δ 0) (δ L)
      _ ≤ dist (X T) z * Real.exp (K * (T - s)) := hX.backward hstat hk hs.2.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1.le) K.coe_nonneg)) dist_nonneg
  have hz' := extend_le hL continuousOn_const
    ((continuous_id.dist continuous_const).mul continuous_const).continuousOn hbound z hz
  exact (lt_min (hδ 0) (hδ L)).not_ge (by simpa using hz')

end BoundaryControl.Proof
