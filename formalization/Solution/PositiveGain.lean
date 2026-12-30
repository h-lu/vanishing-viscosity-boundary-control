module

public import Solution.Frequency

/-! A positive reserve in the short-time rate, stable under the small strict margin used for interpolation. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


def baseGain (L : ℝ) (a c : ℝ → ℝ) (T Ω : ℝ) := grossLimit L a c Ω Ω - T*Ω/2

theorem log_deriv (he : 0 < E) (hs : 0 ≤ s) :
    HasDerivAt (fun t => ratioLog t t E) (1/radius s E) s := by
  have hv := he.trans_le (le_radius s E)
  have ht : 0 < E^2+s^2 := by positivity
  have hd := ((((hasDerivAt_id' s).pow 2).const_add (E^2)).sqrt ht.ne').add
    (hasDerivAt_id' s)
  have hp : (radius s E+s)/E ≠ 0 := by positivity
  convert (hd.div_const E).log hp using 1
  · rfl
  simp only [radius] at hv ⊢
  simp
  field_simp
  ring

theorem log_lower (he : 0 < E) (hs : 0 ≤ s) (ht : s ≤ t) :
    (t-s)/radius t E ≤ ratioLog t t E - ratioLog s s E := by
  let f := fun x => ratioLog x x E - x/radius t E
  have hd (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivAt f (1/radius x E - 1/radius t E) x :=
    (log_deriv he (hs.trans hx.1)).sub ((hasDerivAt_id' x).div_const _)
  have hm : MonotoneOn f (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hd _ hx').deriv,sub_nonneg]
    exact one_div_le_one_div_of_le (he.trans_le (le_radius _ _)) (radius_mono (hs.trans hx'.1) hx'.2 _)
  have h := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold f at h
  rw [sub_div]
  linarith

theorem gross_lower (B : Band L a c 0) (hs : 0 ≤ s) (ht : s ≤ t) :
    (t-s)/2*spanLimit L a c t ≤ grossLimit L a c t t - grossLimit L a c s s := by
  apply le_of_tendsto_of_tendsto ((span_limit B t).const_mul ((t-s)/2))
    ((gross_limit B t (hs.trans ht)).sub (gross_limit B s hs))
  filter_upwards [staged B] with x hx
  have G := hx.some
  simp only [gross,span,spanTime,Function.comp_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans _ (le_of_eq (show x.h*(ratioLog t t i.energy - ratioLog s s i.energy) = _ by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_lower (G.positive i) hs ht) G.hh.le)
  exact le_of_eq (by ring)

theorem gross_zero (B : Band L a c 0) : grossLimit L a c 0 0 = 0 := by
  apply tendsto_nhds_unique (gross_limit B 0 (le_refl 0))
  apply tendsto_const_nhds.congr'
  filter_upwards [staged B] with x hx
  symm
  rw [gross,Finset.sum_eq_zero,mul_zero]
  exact fun i _ => by simp [ratioLog,radius_zero (hx.some.positive i).le,(hx.some.positive i).ne']

theorem choose_positive (B : Band L a c 0) (hT : 0 < T) (ht : T < tauReal L a)
    (hε : 0 < ε) :
    ∃ Ω : ℝ, 0 < Ω ∧ T/2 < spanLimit L a c Ω ∧ spanLimit L a c Ω < T ∧
      (T-spanLimit L a c Ω)*Ω < ε ∧ 0 < baseGain L a c T Ω := by
  have h₀ : T < spanLimit L a c 0 := ht.trans_eq (span_zero B).symm
  have hf : Tendsto (spanLimit L a c) (𝓝[>] 0) (𝓝 (spanLimit L a c 0)) :=
    (span_cont B 0 le_rfl).mono Ioi_subset_Ici_self
  obtain ⟨s,(hs : 0 < s),hs'⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (hf.eventually_const_lt h₀)).exists
  have hη := mul_pos hs (sub_pos.mpr hs')
  obtain ⟨Ω,hΩ,h₁,h₂,h₃⟩ := choose_span B hT hs.le hs'.le (lt_min hε hη)
  obtain ⟨hε',hη'⟩ := lt_min_iff.mp h₃
  refine ⟨Ω,hs.trans hΩ,h₁,h₂,hε',?_⟩
  unfold baseGain
  linarith only [gross_lower B hs.le hΩ.le,gross_lower B (le_refl 0) hs.le,
    gross_zero B,hη',mul_pos hs (sub_pos.mpr h₂)]

end BoundaryControl.Proof.Short
