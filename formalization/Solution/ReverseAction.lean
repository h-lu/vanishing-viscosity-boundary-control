module

public import Solution.Attenuation

/-! A shifted action bound with a summable spectral tail at every time strictly above the transit threshold. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K : ℝ}
open HalfLine
variable {u : Modes L a c h} {b : Level L a c h → ℝ}


theorem A_mono (L : ℝ) (ha : ContinuousOn a (Icc 0 L)) : Monotone (A L a) := by
  intro E R h
  exact integral_mono_ae (integrable_dx ((cont_V ha).add continuousOn_const).sqrt)
    (integrable_dx ((cont_V ha).add continuousOn_const).sqrt)
    (Eventually.of_forall fun _ => Real.sqrt_le_sqrt (add_le_add le_rfl h))

theorem A_slope (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (he : 0 ≤ E) (hr : E ≤ R) : A L a R - A L a E ≤ (R-E)*tauReal L a := by
  have hs := (drift_sign hL ha).mp hm
  have hi (z : ℝ) : Integrable (fun t => Real.sqrt (V a t+z)) (dx L) :=
    integrable_dx ((cont_V ha).add continuousOn_const).sqrt
  have hi' : Integrable (fun t => (p a t)⁻¹) (dx L) :=
    integrable_dx ((cont_p ha).inv₀ (fun _ ht => (p_pos hs ht).ne'))
  rw [A,A,tauReal,← integral_sub (hi R) (hi E),← integral_const_mul]
  apply integral_mono_ae ((hi R).sub (hi E)) (hi'.const_mul _)
  filter_upwards [ae_Icc L] with t ht
  have hp := p_pos hs ht
  have hv : 0 < V a t := pow_pos hp 2
  have hx : p a t ≤ Real.sqrt (V a t+E) := by
    rw [← root_zero a t]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl he)
  have hy := Real.sqrt_le_sqrt (add_le_add (le_refl (V a t)) hr)
  rw [← div_eq_mul_inv,le_div_iff₀ hp]
  have hd := sub_nonneg.mpr hy
  have ht' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le
    (Real.sqrt_nonneg (V a t+R)) hx) hd
  simp only [Pi.sub_apply]
  linarith only [ht',Real.sq_sqrt (add_nonneg hv.le he),Real.sq_sqrt (add_nonneg hv.le (he.trans hr))]

theorem extended_action (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (ht : tauReal L a ≤ T) (he : m L a ≤ E) : G L a E - T*E ≤ reverseRate L a T := by
  have hg := reverse_greatest hL ha T
  rcases le_total E (V a L) with h|h
  · exact hg.2 ⟨E,⟨he,h⟩,rfl⟩
  have hv := m_le ha (right_mem_Icc.mpr hL.le)
  refine le_trans ?_ (hg.2 ⟨V a L,⟨hv,le_rfl⟩,rfl⟩)
  simp only [G,d,full_allowed hL ha h,full_allowed hL ha (le_refl (V a L)),
    intervalIntegral.integral_same]
  linarith only [A_slope hL ha hm (hm.le.trans hv) h,
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]

def reverseSurplus (L : ℝ) (a : ℝ → ℝ) (T δ : ℝ) :=
  reverseRate L a T + δ*(V a L + 2*T)

theorem shifted_action (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hm : 0 < m L a)
    (hd : 0 < δ) (ht : tauReal L a ≤ T-δ) (he : m L a ≤ E+2*δ) :
    P L a + A L a E - T*E - 2*d L a (E+2*δ) ≤ reverseSurplus L a T δ - δ*E := by
  have hg := extended_action hL ha hm ht he
  obtain ⟨e,he',heq⟩ := (reverse_greatest hL ha (T-δ)).1
  have hj : G L a e - T*e ≤ reverseRate L a T := (reverse_greatest hL ha T).2 ⟨e,he',rfl⟩
  unfold G at hg
  rw [← heq] at hg
  unfold reverseSurplus
  linarith only [hg,hj,mul_le_mul_of_nonneg_left he'.2 hd.le,
    sq_nonneg δ,A_mono L ha (show E ≤ E+2*δ by linarith)]

theorem reverseSurplus_small (L : ℝ) (a : ℝ → ℝ) (ht : tauReal L a < T) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ tauReal L a ≤ T-δ ∧ reverseSurplus L a T δ < reverseRate L a T + ε := by
  have ht' : Tendsto (reverseSurplus L a T) (𝓝[>] 0) (𝓝 (reverseRate L a T)) := by
    have hc : Continuous (reverseSurplus L a T) := by unfold reverseSurplus; fun_prop
    simpa only [ContinuousWithinAt,reverseSurplus,zero_mul,add_zero] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0))
  obtain ⟨d,hd,h,h'⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (sub_pos.mpr ht)).filter_mono nhdsWithin_le_nhds).and
      (ht'.eventually_lt_const (lt_add_of_pos_right _ he)))).exists
  exact ⟨d,hd,by linarith,h'⟩

end BoundaryControl.Proof.Spectrum
