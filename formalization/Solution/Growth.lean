module

public import Solution.SpatialEnergy

/-! Uniqueness and subexponential growth in the energy variable. Modal values include the original boundary flux. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E : ℝ} {z : ℂ} {a c q u : ℝ → ℝ} {f g : ℝ → ℂ}


theorem System.constant_bound (s : System L h q z f g) (hL : 0 < L) (hh : 0 < h)
    {k : ℝ} (hk : 0 < k) (hl : ∀ x ∈ Icc 0 L, |q x| + ‖z‖ ≤ k)
    (hx : x ∈ Icc 0 L) :
    k * ‖f x‖^2 + ‖g x‖^2 ≤ (k * ‖f 0‖^2 + ‖g 0‖^2) * Real.exp (x*(2*Real.sqrt k/h)) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) :
      ∃ r, HasDerivAt (fun _ => k) r t ∧
        |r|/k + (‖(k:ℂ) + (q t-z)‖ / Real.sqrt k)/h ≤ 2*Real.sqrt k/h := by
    refine ⟨0,hasDerivAt_const _ _,?_⟩
    rw [abs_zero,zero_div,zero_add]
    apply div_le_div_of_nonneg_right _ hh.le
    rw [div_le_iff₀ (Real.sqrt_pos_of_pos hk),mul_assoc,← sq,Real.sq_sqrt hk.le]
    apply ((norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)).trans
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,Real.norm_eq_abs]
    linarith [hl t (Ioo_subset_Icc_self ht)]
  have h₁ := s.energy hL hh (k := fun _ => k) continuousOn_const (fun _ _ => hk)
    (b := fun _ => 2*Real.sqrt k/h) continuousOn_const hd hx
  simpa only [spatialEnergy,Dirichlet.prim,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul] using h₁

theorem System.zero (s : System L h q z f g) (hL : 0 < L) (hh : 0 < h)
    (hc : ContinuousOn q (Icc 0 L)) (hf : f 0 = 0) (hg : g 0 = 0) (hx : x ∈ Icc 0 L) :
    f x = 0 ∧ g x = 0 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let k := 1+|M|+‖z‖
  have hk : 0 < k := by unfold k; positivity
  have hl (t : ℝ) (ht : t ∈ Icc 0 L) : |q t| + ‖z‖ ≤ k := by
    unfold k
    rw [← Real.norm_eq_abs]
    linarith [hM t ht,le_abs_self M]
  have he := s.constant_bound hL hh hk hl hx
  rw [hf,hg,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_mul] at he
  constructor
  · by_contra hu
    linarith [mul_pos hk (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)),sq_nonneg ‖g x‖]
  · by_contra hu
    linarith [mul_nonneg hk.le (sq_nonneg ‖f x‖),sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)]

namespace Medium

variable (H : Medium L a c h)

theorem mode_eq (hu : Mode L a c h E u) (hx : x ∈ Icc 0 L) :
    (u x:ℂ) = (↑(h * D L u 0):ℂ) * H.Y E x ∧
    (↑(h * D L u x):ℂ) = (↑(h * D L u 0):ℂ) * H.U E x := by
  have hs := (mode_system H hu).sub_mul (H.system E) (↑(h * D L u 0):ℂ)
  have e := hs.zero H.hL H.hh H.cont (by simp [hu.2.1,H.Y_zero]) (by simp [H.U_zero]) hx
  exact ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2⟩

theorem level_eq (i : Level L a c h) (hx : x ∈ Icc 0 L) :
    (i.φ x : ℂ) = (i.flux:ℂ) * H.Y i.energy x := (H.mode_eq i.mode hx).1

theorem growth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (z : ℂ) (x : ℝ), x ∈ Icc 0 L → ‖H.Y z x‖ ≤ Real.exp (C + ε*‖z‖) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn H.cont
  refine ⟨ε*(1+|M|)+(L/h)^2/(4*ε),?_⟩
  intro z x hx
  let k := 1+|M|+‖z‖
  have hk : 0 < k := by unfold k; positivity
  have hl (t : ℝ) (ht : t ∈ Icc 0 L) : |Q L a c h t| + ‖z‖ ≤ k := by
    unfold k
    rw [← Real.norm_eq_abs]
    linarith [hM t ht,le_abs_self M]
  have he := (H.system z).constant_bound H.hL H.hh hk hl hx
  simp only [H.Y_zero,H.U_zero,norm_zero,norm_one,zero_pow (by decide : 2 ≠ 0),one_pow,
    mul_zero,zero_add,one_mul] at he
  have hl' : x/h * Real.sqrt k ≤ ε*k+(L/h)^2/(4*ε) := by
    apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx.2 H.hh.le)
      (Real.sqrt_nonneg _))
    have hs := sq_nonneg (2*ε*Real.sqrt k - L/h)
    rw [sub_sq,mul_pow,Real.sq_sqrt hk.le] at hs
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _),← Real.exp_add]
  calc
    ‖H.Y z x‖^2 ≤ k*‖H.Y z x‖^2 + ‖H.U z x‖^2 := by
      apply le_add_of_le_of_nonneg _ (sq_nonneg _)
      exact le_mul_of_one_le_left (sq_nonneg _) (by unfold k; simp [add_assoc]; positivity)
    _ ≤ _ := he.trans (Real.exp_le_exp.mpr (by simp only [k,div_eq_mul_inv] at hl' ⊢; linarith))

end Medium

end BoundaryControl.Proof.Spectrum
