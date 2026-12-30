module

public import Solution.BoundedLayer

/-! Extraction of a profile satisfying the linear turning equation, with both normalizations retained. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


theorem bounded_ultra {ι : Type} {l : Ultrafilter ι} {F : ι → ℝ}
    (h : ∃ B : ℝ, ∀ᶠ i in (l : Filter ι), |F i| ≤ B) :
    ∃ z : ℝ, Tendsto F (l : Filter ι) (𝓝 z) := by
  obtain ⟨B,hb⟩ := h
  have hm : (l.map F : Filter ℝ) ≤ 𝓟 (Icc (-B) B) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact hb.mono fun i hi => abs_le.mp hi
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map F) hm
  rw [Ultrafilter.coe_map] at hz
  exact ⟨_,hz⟩

theorem bounded_output (M : ℝ) :
    ∃ B : ℝ, ∀ᶠ a in layers M, |a.output| ≤ B := by
  obtain ⟨R,⟨hr,hs⟩,hm⟩ := ((tail_zone M).and (eventually_ge_atTop M)).exists
  obtain ⟨B,hb,h⟩ := bounded_local M R
  refine ⟨(B^2+M*R*B^2)*Real.exp (tailError M R),?_⟩
  filter_upwards [h,layers_long M R] with a ha hl
  have hp := zero_lt_one.trans_le hr
  have ht : R ∈ Icc (-a.l) a.r := ⟨(neg_nonpos.mpr a.lp.le).trans hp.le,hl.2⟩
  have hq := a.right ht hp
  have hm' := a.low _ ht
  have hu := a.local_q ht
  rw [abs_of_pos hp,← abs_neg (a.q R),abs_of_pos hq] at hm' hu
  have hq' := a.right (right_mem_Icc.mpr (by linarith [a.lp,a.rp])) a.rp
  have he : 0 ≤ a.output := by
    unfold Layer.output Layer.mass action
    positivity
  have hk := Real.one_le_sqrt.mpr (le_of_mul_le_mul_left ((mul_one M).trans_le
    (hm.trans hm')) a.mp)
  rw [abs_of_nonneg he]
  refine (a.outgoing hr hs hl.2).right.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  obtain ⟨h₁,h₂⟩ := ha R ⟨by linarith,le_rfl⟩
  unfold Layer.mass action
  apply (div_le_self (by positivity) hk).trans
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  exact add_le_add h₂' (mul_le_mul hu h₁' (sq_nonneg _) (hq.le.trans hu))

structure Profile (M : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  out : ℝ
  du : ∀ t, HasDerivAt u (v t) t
  dv : ∀ t, HasDerivAt v (-t*u t) t
  up : ∀ t, t ≤ 0 → 0 ≤ u t
  vp : ∀ t, t ≤ 0 → 0 ≤ v t
  incoming : ∀ R : ℝ, 1 ≤ R → (M^2)^2/R ≤ 1/2 →
    Ratio (tailError M R) (Real.exp (-linearArea R)) (grow R (u (-R)) (v (-R)))
  outgoing : ∀ R : ℝ, 1 ≤ R → (M^2)^2/R ≤ 1/2 →
    Ratio (tailError M R) (action R (u R) (v R)) out

variable {l : Filter (Layer M)} (hl : l ≤ layers M)
  (hu : ∀ t, Tendsto (fun a => a.u t) l (𝓝 (u t)))
  (hv : ∀ t, Tendsto (fun a => a.v t) l (𝓝 (v t)))

theorem local_box (t : ℝ) : t ∈ Ioo (-(|t|+1)) (|t|+1) := by
  constructor <;> linarith [neg_le_abs t,le_abs_self t]

include hl hu in
theorem joint_u (t : ℝ) : Tendsto (fun z => z.1.u z.2) (l ×ˢ 𝓝 t) (𝓝 (u t)) := by
  obtain ⟨B,_,hb⟩ := bounded_local M (|t|+1)
  apply joint_limit (M := B) (local_box t) (hu t)
  filter_upwards [hb.filter_mono hl,(layers_long M (|t|+1)).filter_mono hl] with a ha ht
  exact ⟨a.uc.mono (Icc_subset_Icc (neg_le_neg ht.1) ht.2),
    fun _ h => ⟨_,a.du _ (Ioo_subset_Ioo (neg_le_neg ht.1) ht.2 h),
      (ha _ (Ioo_subset_Icc_self h)).2⟩⟩

include hl hv in
theorem joint_v (t : ℝ) : Tendsto (fun z => z.1.v z.2) (l ×ˢ 𝓝 t) (𝓝 (v t)) := by
  obtain ⟨B,_,hb⟩ := bounded_local M (|t|+1)
  apply joint_limit (M := M*(|t|+1)*B) (local_box t) (hv t)
  filter_upwards [hb.filter_mono hl,(layers_long M (|t|+1)).filter_mono hl] with a ha ht
  refine ⟨a.vc.mono (Icc_subset_Icc (neg_le_neg ht.1) ht.2),fun x h => ?_⟩
  have hi := Ioo_subset_Ioo (neg_le_neg ht.1) ht.2 h
  have hm := a.mp
  refine ⟨_,a.dv _ hi,?_⟩
  rw [abs_mul]
  exact mul_le_mul ((a.local_q (Ioo_subset_Icc_self hi)).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr (Ioo_subset_Icc_self h)) hm.le))
    (ha _ (Ioo_subset_Icc_self h)).1 (abs_nonneg _) (by positivity)

include hl in
theorem joint_q (t : ℝ) : Tendsto (fun z => z.1.q z.2) (l ×ˢ 𝓝 t) (𝓝 (-t)) := by
  apply joint_limit (M := M) (local_box t) ((q_limit M t).mono_left hl)
  filter_upwards [(layers_long M (|t|+1)).filter_mono hl] with a ht
  refine ⟨a.qc.mono (Icc_subset_Icc (neg_le_neg ht.1) ht.2),fun x h => ?_⟩
  have hi := Ioo_subset_Ioo (neg_le_neg ht.1) ht.2 h
  exact ⟨_,a.dq _ hi,a.high _ (Ioo_subset_Icc_self hi)⟩

end BoundaryControl.Proof.Turning
