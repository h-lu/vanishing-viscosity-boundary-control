module

public import Solution.TailTransfer

/-! Moving the initial point and the spectral parameter in the final action. The argument only uses continuity on the physical interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K t r s y : ℝ} {f g : ℝ → ℝ}


theorem trial_action (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (T : ℝ)
    (he : m L a ≤ E) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ R x : ℝ, |R-E| < δ → x ∈ Icc 0 L → |x-lastAllowed L a E| < δ →
      G L a E - T*E - ε ≤ P L a + A L a R - T*R - 2*tailAction L a E δ x := by
  let W := IccExtend hL.le (fun x => V a x)
  have hw : Continuous W := continuous_IccExtend_iff.mpr (cont_V ha).domRestrict
  let f := fun (z : ℝ × ℝ × ℝ) (t : ℝ) => Real.sqrt (W t-E+4*z.2.2)
  have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hd := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := L) hc (show Continuous (fun z : ℝ × ℝ × ℝ => z.2.1) by fun_prop)
  let g := fun z : ℝ × ℝ × ℝ => P L a + A L a z.1 - T*z.1 -
    2*(-(∫ t in L..z.2.1, f z t))
  have hg : Continuous g :=
    ((continuous_const.add ((cont_A hL ha).comp continuous_fst)).sub
      (continuous_const.mul continuous_fst)).sub (continuous_const.mul hd.neg)
  have hg' (R x δ : ℝ) (hx : x ∈ Icc 0 L) :
      g (R,x,δ) = P L a + A L a R - T*R - 2*tailAction L a E δ x := by
    unfold g tailAction
    rw [← intervalIntegral.integral_symm]
    congr 2
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro t ht
    unfold f
    rw [show W t = V a t from IccExtend_of_mem hL.le _ ⟨hx.1.trans ht.1,ht.2⟩]
  let b := lastAllowed L a E
  have h₀ : g (E,b,0) = G L a E - T*E := by
    rw [hg' _ _ _ (allowed_greatest hL ha he).1.1]
    simp only [tailAction,mul_zero,add_zero,G,d]
    ring
  obtain ⟨r,hr,hb⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := (E,b,0))) ε hε
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hr zero_lt_one)
  have h₁ := (lt_min_iff.mp hδ').1
  refine ⟨δ,hδ,(lt_min_iff.mp hδ').2,fun R x hu hx hv => ?_⟩
  have ht : dist (R,x,δ) (E,b,(0:ℝ)) < r := by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hδ,max_lt_iff]
    exact ⟨hu.trans h₁,hv.trans h₁,h₁⟩
  have hp := hb ht
  rw [Real.dist_eq,hg' _ _ _ hx,h₀] at hp
  linarith [(abs_lt.mp hp).1]

theorem poly_exp_gap {p q : ℝ} (hp : p < q) (C : ℝ) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C * Real.exp (p/h) < h^n * Real.exp (q/h) := by
  obtain ⟨r,hr,hq⟩ := exists_between hp
  let s := (q-r)/((n:ℝ)+1)
  have hs : 0 < s := div_pos (sub_pos.mpr hq) (by positivity)
  have h₁ : r + n*s ≤ q := by
    have he : (n+1:ℝ)*s = q-r := mul_div_cancel₀ _ (by positivity)
    linarith
  filter_upwards [exp_gap hr (pow_pos hs n) C,self_mem_nhdsWithin] with h he (hh : 0 < h)
  have h₂ : s ≤ h * Real.exp (s/h) :=
    (div_le_iff₀' hh).mp (by linarith [Real.add_one_le_exp (s/h)])
  apply he.trans_le
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h₂ n) (Real.exp_pos _).le).trans
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add,← mul_div_assoc,← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) hh.le)) (by positivity)

end BoundaryControl.Proof.Spectrum
