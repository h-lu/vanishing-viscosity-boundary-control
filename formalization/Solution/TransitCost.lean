module

public import Solution.Pulse
public import Solution.Delay
public import Solution.LiftMoment
public import Solution.EarlyCost

/-! Divergence strictly before twice the transit time via delayed exponential tests. Both signs use the same argument. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof

namespace Spectrum

open HalfLine

variable {L T h b r t : ℝ} {a c : ℝ → ℝ}

theorem Level.rate_injective (L : ℝ) (a c : ℝ → ℝ) (hh : 0 < h) :
    Function.Injective (Level.rate (L := L) (a := a) (c := c) (h := h)) :=
  fun i j he => i.energy_inj j ((div_left_inj₀ hh.ne').mp he)

def reflected (F : Finset (Level L a c h)) (p : Polynomial ℝ) : HalfLine.Space :=
  ∑ i ∈ Finset.range (p.natDegree+1),
    p.coeff i • (product F Level.rate ((i:ℝ)+1) • kernel ((i:ℝ)+1))

theorem reflect_limit (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a)
    {F : (h : ℝ) → Finset (Level L a c h)}
    (hf : Tendsto (fun h => mass (F h)) (𝓝[>] (0:ℝ)) (𝓝 t)) (p : Polynomial ℝ) :
    Tendsto (fun h => reflected (F h) p) (𝓝[>] (0:ℝ)) (𝓝 (vector p (2*t))) := by
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.smul
    ((prod_delay hL ha hc hm hf (show 0 < (i:ℝ)+1 by positivity)).smul tendsto_const_nhds)

theorem no_bounded_moments (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a)
    (hT : 0 < T) (ht : T < 2*t) (ht' : t < transit L a)
    (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ¬∃ f : Data T, ‖f‖ ≤ C ∧
      ∀ i : Level L a c h, (∫ u, f (T-u) * Real.exp (-i.rate*u) ∂dx T) +
        Real.exp (-i.rate*T)/(i.rate+r) = 0 := by
  let Y := Real.exp (r*T) • future T hr
  let v := test T (2*t)
  have hval : 0 < inner ℝ Y v := by
    rw [show Y = _ from rfl,real_inner_smul_left]
    exact mul_pos (Real.exp_pos _) (test_future hT hr ht)
  let M := C + ‖Y‖
  have hM : 0 ≤ M := add_nonneg hC (norm_nonneg _)
  obtain ⟨ε,hε,hε'⟩ := exists_pos_mul_lt hval (M*(2*‖kernel 1‖+1))
  obtain ⟨p,hp,hp'⟩ := approximate_test T (hT.trans ht).le hε
  obtain ⟨F,hF⟩ := select_levels hL ha hc hm (show 0 ≤ t by linarith) ht'
  have hb := (reflect_limit hL ha hc hm hF p).norm.eventually_lt_const
    (hp'.trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [hb,energy_gap hL ha hc (half_lt_self hm),self_mem_nhdsWithin]
    with h hh' he (hh : 0 < h)
  rintro ⟨f,hf,hmom⟩
  let w := short f + Y
  have hw : ‖w‖ ≤ M := (norm_add_le _ _).trans (add_le_add
    ((short_norm f).trans_le hf) le_rfl)
  have hpos (i : Level L a c h) : 0 < i.rate := div_pos ((half_pos hm).trans_le (he i)) hh
  have hz (i : Level L a c h) (_ : i ∈ F h) : inner ℝ w (kernel i.rate) = 0 := by
    unfold w Y
    rw [inner_add_left,real_inner_smul_left,short_inner _ (kernel_ae (hpos i)),
      future_gram hT.le hr (hpos i)]
    exact hmom i
  have hu : |inner ℝ w (vector p 0)| ≤ ‖w‖ * ‖reflected (F h) p‖ := by
    rw [vector_zero]
    exact projection_bound (F h) hpos (Level.rate_injective L a c hh) w hz _
      (fun i : ℕ => (i:ℝ)+1) p.coeff (fun _ _ => by positivity)
  have h₁ := hu.trans (mul_le_mul hw hh'.le (norm_nonneg _) hM)
  have h₂ := (abs_real_inner_le_norm w (vector p 0 - v)).trans
    (mul_le_mul hw hp (norm_nonneg _) hM)
  have hv : inner ℝ w v = inner ℝ Y v := by
    unfold w v
    rw [inner_add_left,test_short,zero_add]
  rw [inner_sub_right,hv] at h₂
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem double_diverges (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a) (hT : 0 < T)
    (ht : T < 2 * transit L a) :
    Tendsto (fun h => cost L a c h T) (𝓝[>] (0:ℝ)) (𝓝 ⊤) := by
  obtain ⟨r,hr,hb⟩ := lift_small_h hL ha hc hm
  obtain ⟨t,ht₁,ht₂⟩ := exists_between (show T/2 < transit L a by linarith)
  apply ENNReal.tendsto_nhds_top
  intro n
  have hn := no_bounded_moments hL ha hc hm hT (show T < 2*t by linarith) ht₂ hr
    (show (0:ℝ) ≤ n * Real.sqrt L by positivity)
  filter_upwards [self_mem_nhdsWithin,hn,hb,energy_gap hL ha hc (half_lt_self hm)]
    with h (hh : 0 < h) hno hB hg
  obtain ⟨B⟩ := hB
  apply lt_of_not_ge
  intro he
  apply hno
  apply control_moments ⟨hL,ha,hc,hh⟩ hr B
    (fun i => (half_pos hm).trans_le (hg i)) (Nat.cast_nonneg n)
  simpa using he

end Spectrum

variable {L T : ℝ} {a c : ℝ → ℝ}

/-- Unbounded cost below the larger, twice-transit threshold. -/
theorem before_tau (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hT : 0 < T)
    (ht : ENNReal.ofReal T < tau L a) :
    Tendsto (fun h => cost L a c h T) (𝓝[>] (0:ℝ)) (𝓝 ⊤) := by
  rcases (m_nonneg hL ha.continuousOn).eq_or_lt with hm|hm
  · apply early_diverges hL ha hc hT
    rw [tau_top_of_zero hL ha hm.symm,ENNReal.top_div_of_ne_top (by norm_num)]
    exact ENNReal.ofReal_lt_top
  · apply Spectrum.double_diverges hL ha hc hm hT
    rw [tau_eq_twice ha.continuousOn ((drift_sign hL ha.continuousOn).mp hm)] at ht
    exact lt_of_not_ge fun h => ht.not_ge (ENNReal.ofReal_le_ofReal h)

theorem tau_le_uniform (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) : tau L a ≤ uniformTime L a c := by
  apply le_sInf
  rintro _ ⟨T,⟨hT,he⟩,rfl⟩
  exact le_of_not_gt fun h => he.ne (before_tau hL ha hc hT h).limsup_eq

end BoundaryControl.Proof
