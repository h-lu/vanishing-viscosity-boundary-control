module

public import Solution.PatchRoot

/-! Uniform bounds on two spatial derivatives and a quantitative criterion for a scaled crossing. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}


theorem q_bounds (B : Band L a c 0) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x ∈ Icc 0 L,
      |D L (Q L a c h) x| ≤ N ∧ |D L (D L (Q L a c h)) x| ≤ N := by
  obtain ⟨M,_,hm⟩ := Q_deriv_bound B
  obtain ⟨A,_,h₁⟩ := d_bound B.hL (V_smooth B.ha)
  obtain ⟨K,hK,h₂⟩ := d_bound B.hL (W_smooth B.hL B.ha B.hc)
  refine ⟨max 1 (max M (A+K)),le_max_left _ _,fun h hh hs x hx => ⟨?_,?_⟩⟩
  · exact (hm h hh hs x hx).trans (le_max_of_le_right (le_max_left _ _))
  apply le_max_of_le_right
  apply le_max_of_le_right
  rw [q_second B h hx]
  refine (abs_add_le _ _).trans (add_le_add (h₁ _ hx) ?_)
  rw [abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (h₂ _ hx) hh.le).trans (mul_le_of_le_one_left hK.le hs)

theorem regular_of_bounds (B : Band L a c 0) (hh : 0 < h)
    (hM : 1 ≤ M) (hy : 0 ≤ y) (hb : b ∈ Ioo y L) (he : Q L a c h b = E)
    (hs : 0 < D L (Q L a c h) b)
    (hd : ∀ x ∈ Icc y L, |D L (D L (Q L a c h)) x| * (L-y) ≤ M*D L (Q L a c h) b)
    (hw : ∀ x ∈ Icc y L, |D L (Q L a c h) x| ≤ M*D L (Q L a c h) b)
    (hl : ∀ x ∈ Icc y L, |x-b| * D L (Q L a c h) b ≤ M * |Q L a c h x-E|)
    (hr : ∀ x ∈ Icc y L, 0 ≤ (x-b)*(Q L a c h x-E)) :
    Regular M L y b h a c E := by
  have hc := q_smooth B h
  have hg := d_smooth B.hL hc
  exact ⟨hM,hh,hb.1,hb.2,(hc.continuousOn.sub continuousOn_const).mono (Icc_subset_Icc_left hy),
    hg.continuousOn.mono (Icc_subset_Icc_left hy),
    fun _ hx => (d_at hc (Ioo_subset_Ioo_left hy hx)).sub_const _,
    fun _ hx => ⟨_,d_at hg (Ioo_subset_Ioo_left hy hx),hd _ (Ioo_subset_Icc_self hx)⟩,
    sub_eq_zero.mpr he,hs,hl,hw,hr⟩

theorem major_factor (hL : 0 < L) (hk : 0 < k) (hn : 0 < N) :
    ∃ M : ℝ, 1 ≤ M ∧ N ≤ M*k ∧ N*L ≤ M*k := by
  refine ⟨1+(N+N*L)/k,le_add_of_nonneg_right (by positivity),?_⟩
  rw [add_mul,div_mul_cancel₀ _ hk.ne']
  constructor <;> linarith [mul_pos hn hL]

end BoundaryControl.Proof.Endpoint
