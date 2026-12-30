module

public import Solution.NegativeGrowth

/-! A one-dimensional Rellich identity bounds the stress uniformly in the viscosity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


private theorem peak {f u w : ℝ → ℝ} {C : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L)
    (hf : ContinuousOn f (Icc 0 L)) (hu : ContinuousOn u (Icc 0 L))
    (hw : ContinuousOn w (Icc 0 L)) (hd : ∀ y ∈ Ioo 0 L, HasDerivAt f (w y) y)
    (hc : 0 ≤ C) (hb : ∀ y ∈ Icc 0 L, |w y| ≤ C * u y ^2)
    (hn : pair L u u = 1) (hi : (∫ t, f t ∂dx L) ≤ E) :
    f x ≤ E/L + 2*C := by
  have hm (y : ℝ) (hy : y ∈ Icc 0 L) : |f y - f 0| ≤ C := by
    have h₁ : Icc 0 y ⊆ Icc 0 L := Icc_subset_Icc_right hy.2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 (hf.mono h₁)
      (fun _ ht => hd _ (Ioo_subset_Ioo_right hy.2 ht))
      ((hw.mono h₁).intervalIntegrable_of_Icc hy.1),← Real.norm_eq_abs]
    have h₂ : ContinuousOn (fun t => C * u t ^2) (Icc 0 L) :=
      continuousOn_const.mul (hu.pow 2)
    have h₃ := integrable_dx h₂
    rw [← integral_dx hy.1]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae ((integrable_dx hw).norm.mono_measure (dx_mono hy.2))
      (h₃.mono_measure (dx_mono hy.2)) ?_).trans
    · apply (integral_mono_measure (dx_mono hy.2)
        (Eventually.of_forall fun t => mul_nonneg hc (sq_nonneg _)) h₃).trans_eq
      simp only [integral_const_mul,sq]
      rw [← pair,hn,mul_one]
    · filter_upwards [ae_Icc y] with t ht using (Real.norm_eq_abs _).trans_le (hb _ (h₁ ht))
  have h₁ : L * (f x - 2*C) ≤ E := by
    rw [← int_const_dx hL.le]
    refine le_trans (integral_mono_ae (integrable_const _) (integrable_dx hf) ?_) hi
    filter_upwards [ae_Icc L] with t ht
    linarith [(abs_le.mp (hm x hx)).2,(abs_le.mp (hm t ht)).1]
  exact sub_le_iff_le_add.mp ((le_div_iff₀' hL).mpr h₁)

theorem Q_deriv_bound (B : Band L a c 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M := by
  have hs : Smooth L (W L a c) := (W_smooth B.hL B.ha B.hc).of_le (by simp)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (D_cont B.hL hs)
  refine ⟨B.N+|K|,add_pos_of_pos_of_nonneg B.npos (abs_nonneg _),fun h hh hs' t ht => ?_⟩
  have hd : D L (Q L a c h) t = D L (V a) t + h * D L (W L a c) t := by
    change derivWithin (V a + fun y => h * W L a c y) (Icc 0 L) t = _
    unfold D
    rw [derivWithin_add ((V_smooth B.ha).differentiableOn (by simp) t ht)
      ((hs.differentiableOn (by decide) t ht).const_mul h),derivWithin_const_mul_field]
  rw [hd]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hh]
  exact add_le_add (B.V_bound _ ht) ((mul_le_of_le_one_left (abs_nonneg _) hs').trans
    ((Real.norm_eq_abs _).symm.trans_le ((hK _ ht).trans (le_abs_self _))))

namespace Level

variable (i : Level L a c h)

def stress (t : ℝ) := (h * D L i.φ t)^2 + (i.energy - Q L a c h t) * i.φ t ^ 2

theorem stress_deriv (H : Medium L a c h) (hx : x ∈ Ioo 0 L) :
    HasDerivAt i.stress (-D L (Q L a c h) x * i.φ x ^2) x := by
  have hq : Smooth L (Q L a c h) := ((V_smooth H.ha).add
    (contDiffOn_const.mul (W_smooth H.hL H.ha H.hc))).of_le (by simp)
  have hd := (((DD_at i.smooth hx).const_mul h).pow 2).add
    (((D_at hq hx).const_sub i.energy).mul ((D_at i.smooth hx).pow 2))
  convert hd using 1 <;> try rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  linear_combination 2 * D L i.φ x * mode_ode i.mode hx

theorem stress_upper (G : Gapped L a c h) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M) (hx : x ∈ Icc 0 L) :
    i.stress x ≤ 2*i.energy/L + 2*M := by
  have H := G.H
  have hq : Smooth L (Q L a c h) := ((V_smooth H.ha).add
    (contDiffOn_const.mul (W_smooth H.hL H.ha H.hc))).of_le (by simp)
  have hf : ContinuousOn i.stress (Icc 0 L) :=
    ((continuousOn_const.mul (D_cont H.hL i.smooth)).pow 2).add
      ((continuousOn_const.sub H.cont).mul (i.cont.pow 2))
  refine peak H.hL hx hf i.cont (((D_cont H.hL hq).neg).mul (i.cont.pow 2))
    (fun _ ht => i.stress_deriv H ht) hm (fun t ht => ?_) i.norm ?_
  · rw [Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (i.φ t))]
    exact mul_le_mul_of_nonneg_right (hb _ ht) (sq_nonneg _)
  have hg := power_cont H i.smooth 0
  have hi : Integrable (fun x => i.energy * i.φ x^2) (dx L) :=
    integrable_dx (continuousOn_const.mul (i.cont.pow 2))
  refine (integral_mono_ae (integrable_dx hf) ((integrable_dx hg).add hi) ?_).trans_eq ?_
  · filter_upwards [ae_Icc L] with t ht
    simp only [Pi.add_apply,stress,power]
    linarith [mul_nonneg (G.q_pos (E := 0) le_rfl _ ht) (sq_nonneg (i.φ t))]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_dx hg) hi,power_integral H i.smooth,eForm,
      form_mode H i.mode i.smooth i.left i.right,i.norm,integral_const_mul]
    simp only [sq]
    rw [← pair,i.norm]
    ring

end Level

end BoundaryControl.Proof.Spectrum
