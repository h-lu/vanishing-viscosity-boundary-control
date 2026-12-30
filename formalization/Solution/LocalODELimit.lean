module

public import Solution.TurningTails

/-! Limits of scalar ODEs on expanding intervals, with pointwise controls on fixed compact sets. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


theorem variation (hc : ContinuousOn u (Icc A B))
    (hd : ∀ t ∈ Ioo A B, ∃ r, HasDerivAt u r t ∧ |r| ≤ M)
    (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) :
    |u y-u x| ≤ M * |y-x| := by
  have h (a b : ℝ) (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) (hl : a ≤ b) :
      |u b-u a| ≤ M * |b-a| := by
    rcases hl.eq_or_lt with he|he
    · simp [he]
    have hj := Ioo_subset_Ioo ha.1 hb.2
    obtain ⟨c,ht,hs⟩ := exists_deriv_eq_slope u he (hc.mono (Icc_subset_Icc ha.1 hb.2))
      (fun _ ht => (hd _ (hj ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨_,hr,hb⟩ := hd _ (hj ht)
    rw [hr.deriv,eq_div_iff (sub_ne_zero.mpr he.ne')] at hs
    rw [← hs,abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  rcases le_total x y with hl|hl
  · exact h _ _ hx hy hl
  rw [abs_sub_comm,abs_sub_comm y]
  exact h _ _ hy hx hl

variable {ι : Type} {l : Filter ι} {F G : ι → ℝ → ℝ}

theorem joint_limit (hx : x ∈ Ioo A B) (hf : Tendsto (fun i => F i x) l (𝓝 y))
    (hm : ∀ᶠ i in l, ContinuousOn (F i) (Icc A B) ∧
      ∀ t ∈ Ioo A B, ∃ r, HasDerivAt (F i) r t ∧ |r| ≤ M) :
    Tendsto (fun z => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y) := by
  have h := hf.comp (tendsto_fst (g := 𝓝 x))
  have ht := ((tendsto_snd (f := l) (g := 𝓝 x)).sub_const x).abs.const_mul M
  simp only [sub_self,abs_zero,mul_zero] at ht
  have h₁ := h.sub ht
  have h₂ := h.add ht
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have he : ∀ᶠ z in l ×ˢ 𝓝 x, |F z.1 z.2 - F z.1 x| ≤ M * |z.2-x| :=
    eventually_prod_iff.mpr ⟨_,hm,fun y => y ∈ Icc A B,Icc_mem_nhds hx.1 hx.2,
      fun {_} hi {_} hy => variation hi.1 hi.2 (Ioo_subset_Icc_self hx) hy⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (he.mono fun z hz => by dsimp; linarith [(abs_le.mp hz).1])
    (he.mono fun z hz => by dsimp; linarith [(abs_le.mp hz).2])

theorem limit_derivative [NeBot l] (hx : x ∈ Ioo A B)
    (hf : ∀ t, Tendsto (fun i => F i t) l (𝓝 (u t)))
    (hg : Tendsto (fun z => G z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (hd : ∀ᶠ i in l, ContinuousOn (F i) (Icc A B) ∧
      ∀ t ∈ Ioo A B, HasDerivAt (F i) (G i t) t) : HasDerivAt u y x := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε))
  obtain ⟨a,b,⟨ha,hb⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) hQ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb)]
    with z (hz : z ≠ x) (hz' : z ∈ Ioo a b)
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [slope_def_field]
  apply le_of_tendsto ((((hf z).sub (hf x)).div_const (z-x)).dist (tendsto_const_nhds (x := y)))
  filter_upwards [hP,hd] with i hi hd
  have h₁ (p q : ℝ) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p < q) :
      dist ((F i q-F i p)/(q-p)) y ≤ ε/2 := by
    have hj := Ioo_subset_Ioo (he hp).1.1.le (he hq).1.2.le
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (F i) (G i) hpq
      (hd.1.mono (Icc_subset_Icc (he hp).1.1.le (he hq).1.2.le))
      (fun _ ht => hd.2 _ (hj ht))
    rw [← ht']
    exact (h hi (he (Ioo_subset_Ioo hp.1.le hq.2.le ht)).2).le
  rcases hz.lt_or_gt with hlt|hlt
  · rw [← neg_div_neg_eq,neg_sub,neg_sub]
    exact h₁ _ _ hz' ⟨ha,hb⟩ hlt
  exact h₁ _ _ ⟨ha,hb⟩ hz' hlt

end BoundaryControl.Proof.Turning
