module

public import Solution.PacketComparison
public import Solution.RateLimits

/-! An exponential cost obstruction at every time strictly before the characteristic threshold. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof

variable {L T h : ℝ} {a c : ℝ → ℝ}

theorem exp_gap {p q A : ℝ} (hpq : p < q) (hA : 0 < A) (C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, C * Real.exp (p/h) < A * Real.exp (q/h) := by
  have ht : Tendsto (fun h : ℝ => (p-q)/h) (𝓝[>] 0) atBot := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hpq)
  have hw := (Real.tendsto_exp_atBot.comp ht).const_mul C
  rw [mul_zero] at hw
  filter_upwards [hw.eventually_lt_const hA] with h hh
  have he := mul_lt_mul_of_pos_right hh (Real.exp_pos (q/h))
  rw [Function.comp_apply,mul_assoc,← Real.exp_add,sub_div,sub_add_cancel] at he
  exact he

theorem square_cell_lower {f : ℝ → ℝ} {l r A : ℝ} (hf : ContinuousOn f (Icc 0 L))
    (hl : l ≤ r) (hs : Ioo l r ⊆ Ioo 0 L) (ha : 0 ≤ A) (he : ∀ x ∈ Ioo l r, A ≤ f x) :
    (r-l)*A^2 ≤ ∫ x, f x ^ 2 ∂dx L := by
  have hi : Integrable (fun x => f x ^ 2) (dx L) := integrable_dx (hf.pow 2)
  have hm : volume.restrict (Ioo l r) ≤ dx L := Measure.restrict_mono hs le_rfl
  apply le_trans _ (integral_mono_measure hm (Eventually.of_forall fun x => sq_nonneg _) hi)
  rw [show (r-l)*A^2 = ∫ _ in Ioo l r, A^2 by
    rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hl),smul_eq_mul]]
  apply integral_mono_ae (integrable_const _) (hi.mono_measure hm)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact pow_le_pow_left₀ ha (he x hx) _

theorem square_cell_upper {f : ℝ → ℝ} {A : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (he : ∀ t ∈ Icc 0 T, |f t| ≤ A) :
    (∫ t, f t ^ 2 ∂dx T) ≤ T * A^2 := by
  rw [show T*A^2 = ∫ _ in Ioo 0 T, A^2 by
    rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hT,smul_eq_mul]]
  apply integral_mono_ae (integrable_dx (hf.pow 2)) (integrable_const _)
  filter_upwards [ae_Icc T] with t ht
  exact sq_le_sq.mpr ((he t ht).trans (le_abs_self _))

theorem early_cost (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hT : 0 < T)
    (ht : ENNReal.ofReal T < tau L a / 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (r/h)) < cost L a c h T := by
  obtain ⟨B⟩ := Parabolic.exists_bounds hL hT ha (lower_cont hL ha hc.continuousOn) ht
  let C := B.α * Real.exp (-B.M*T) / 2
  let D := (L+1)^2 * B.D * Real.exp (B.M*T)
  let E := (B.α+L) * Real.exp (B.M*T)
  have hC : 0 < C := half_pos (mul_pos B.α_pos (Real.exp_pos _))
  have hP : 0 < 2*B.η*C^2 := mul_pos (mul_pos (by norm_num) B.η_pos) (sq_pos_of_pos hC)
  have hgap : 2*B.ρ - 2*B.ζ < -2*B.ρ := by linarith [B.twice_ρ]
  refine ⟨B.ρ,B.ρ_pos,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (zero_lt_one' ℝ)), exp_gap (neg_lt_neg B.ρ_lt) hC E,
    exp_gap hgap hP (T * D^2)] with h (hh : 0 < h) hh' he hg
  obtain ⟨u,hs,ho⟩ := B.compare_packet ha hc rfl hh hh'.le
  have hwin (x : ℝ) (hx : x ∈ B.window) : C * Real.exp (-B.ρ/h) ≤ u.state T x := by
    apply le_trans _ ((B.under_le hh hx).trans (hs x (Ioo_subset_Icc_self (B.window_sub hx))))
    unfold C E at *
    linarith
  have hst := square_cell_lower (u.state_cont hL ha T) (by linarith [B.η_pos])
    B.window_sub (mul_pos hC (Real.exp_pos _)).le hwin
  have hou := square_cell_upper hT.le u.out_cont.continuousOn ho
  apply lt_of_not_ge
  intro hcost
  have hineq := (cost_le_iff hL ha (Real.exp_pos _).le).mp hcost u
  have hl := hst.trans (hineq.trans (mul_le_mul_of_nonneg_left hou (sq_nonneg _)))
  apply hg.not_ge
  calc
    _ = (B.γ T + B.η - (B.γ T - B.η)) * (C * Real.exp (-B.ρ/h))^2 := by
      rw [show -2*B.ρ/h = -B.ρ/h + -B.ρ/h by ring,Real.exp_add]
      ring
    _ ≤ _ := hl
    _ = _ := by
      rw [show (2*B.ρ - 2*B.ζ)/h = B.ρ/h + B.ρ/h + (-B.ζ/h + -B.ζ/h) by ring]
      simp only [Real.exp_add,D]
      ring

theorem early_diverges (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hT : 0 < T)
    (ht : ENNReal.ofReal T < tau L a / 2) :
    Tendsto (fun h => cost L a c h T) (𝓝[>] (0:ℝ)) (𝓝 ⊤) := by
  obtain ⟨r,hr,he⟩ := early_cost hL ha hc hT ht
  have hd : Tendsto (fun h : ℝ => r/h) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hr
  exact tendsto_nhds_top_mono
    (ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp hd))
    (he.mono fun _ hx => hx.le)

theorem transit_le_time (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) : tau L a / 2 ≤ uniformTime L a c := by
  refine le_sInf ?_
  rintro _ ⟨T,⟨hT,ht⟩,rfl⟩
  exact le_of_not_gt fun h => ht.ne (early_diverges hL ha hc hT h).limsup_eq

/-- The entire degenerate-drift conjunct of the reviewed statement. -/
theorem zero_threshold (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    m L a = 0 → uniformTime L a c = ⊤ ∧ tau L a = ⊤ := by
  intro hm
  have ht := tau_top_of_zero hL ha hm
  have he := transit_le_time hL ha hc
  rw [ht,ENNReal.top_div_of_ne_top (by norm_num)] at he
  exact ⟨top_unique he,ht⟩

end BoundaryControl.Proof
