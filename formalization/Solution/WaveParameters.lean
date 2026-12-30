module

public import Solution.WaveDefect

/-! Uniform choice of the wave number, chirp and all Taylor bounds on an allowed energy interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}


def number (a : ℝ → ℝ) (y s : ℝ) := Real.sqrt (s-V a y)
def chirp (L : ℝ) (a : ℝ → ℝ) (y s : ℝ) := -D L (V a) y/(2*number a y s)

structure Parameters (L y s k r K : ℝ) (a c : ℝ → ℝ) : Prop where
  cut : y ∈ Ioo 0 L
  freq : 0 < k
  exactK : k^2 = s-V a y
  linear : 2*k*r = -D L (V a) y
  one : 1 ≤ K
  size : L ≤ K
  inv : 1/(L-y) ≤ K
  kMax : k ≤ K
  kMin : 1/(2*k) ≤ K
  rMax : |r| ≤ K
  taylor : ∀ h : ℝ, 0 < h → ∀ x ∈ Icc y L,
    |Q L a c h x - V a y - D L (V a) y*(x-y)| ≤ K*(h+(x-y)^2)

theorem parameters (B : Band L a c 0) (J : Patch L a c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s ∈ Icc J.l J.r,
      Parameters L J.y s (number a J.y s) (chirp L a J.y s) K a c := by
  obtain ⟨M,hM,hm⟩ := d_bound B.hL (V_smooth B.ha)
  have hc : Continuous (number a J.y) := by unfold number; fun_prop
  have hp (s : ℝ) (hs : s ∈ Icc J.l J.r) : 0 < number a J.y s :=
    Real.sqrt_pos_of_pos (J.kp.trans (J.left hs))
  have hi : ContinuousOn (fun s => 1/(2*number a J.y s)) (Icc J.l J.r) :=
    continuousOn_const.div (continuousOn_const.mul hc.continuousOn)
      (fun _ hs => (mul_pos (by norm_num) (hp _ hs)).ne')
  have hr : ContinuousOn (chirp L a J.y) (Icc J.l J.r) :=
    continuousOn_const.div (continuousOn_const.mul hc.continuousOn)
      (fun _ hs => (mul_pos (by norm_num) (hp _ hs)).ne')
  obtain ⟨X,hx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc J.l J.r))
  obtain ⟨Y,hy⟩ := isCompact_Icc.exists_bound_of_continuousOn hi
  obtain ⟨Z,hz⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  let K := max 1 (max L (max (1/(L-J.y)) (max M (max B.N (max X (max Y Z))))))
  have h₁ : 1 ≤ K := le_max_left _ _
  have h₂ : L ≤ K := by unfold K; simp
  have h₃ : 1/(L-J.y) ≤ K := by unfold K; simp
  have h₄ : M ≤ K := by unfold K; simp
  have h₅ : B.N ≤ K := by unfold K; simp
  have h₆ : X ≤ K := by unfold K; simp
  have h₇ : Y ≤ K := by unfold K; simp
  have h₈ : Z ≤ K := by unfold K; simp
  refine ⟨K,h₁,fun s hs => ⟨J.y_mem,hp s hs,Real.sq_sqrt (J.kp.trans (J.left hs)).le,
    mul_div_cancel₀ _ (mul_pos (by norm_num) (hp s hs)).ne',h₁,h₂,h₃,?_,?_,?_,?_⟩⟩
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((hx s hs).trans h₆))
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((hy s hs).trans h₇))
  · exact (Real.norm_eq_abs _).symm.trans_le ((hz s hs).trans h₈)
  intro h hh x ht
  have ht' := Icc_subset_Icc_left J.hy.le ht
  have he := taylor B.hL (V_smooth B.ha) (Subset.refl _) hm (Ioo_subset_Icc_self J.y_mem) ht'
  rw [show Q L a c h x - V a J.y - D L (V a) J.y*(x-J.y) =
    h*W L a c x+(V a x-V a J.y-D L (V a) J.y*(x-J.y)) by unfold Q; ring, mul_add K]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (he.trans (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))))
  rw [abs_mul,abs_of_pos hh,mul_comm K h]
  exact mul_le_mul_of_nonneg_left ((B.W_bound _ ht').trans h₅) hh.le

end BoundaryControl.Proof.Endpoint.Wave
