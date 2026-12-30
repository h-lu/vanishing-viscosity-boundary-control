module

public import Solution.SlitLimits

/-! Dependence on the frequency parameter from elementary inverse-radius estimates. -/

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


theorem radius_mono (hs : 0 ≤ s) (ht : s ≤ t) (E : ℝ) :
    radius s E ≤ radius t E :=
  Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ hs ht 2))

theorem radius_increment (_hs : 0 ≤ s) (ht : s ≤ t) (E : ℝ) :
    radius t E ≤ radius s E+(t-s) := by
  have hx := sub_nonneg.mpr ht
  have hp := radius_nonneg s E
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [radius_sq s E,radius_sq t E,mul_le_mul_of_nonneg_right (shift_le_radius s E) hx]

theorem radius_energy_mono (hs : 0 ≤ s) (ht : s ≤ t) (E : ℝ) :
    radius E s ≤ radius E t :=
  Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hs ht 2) le_rfl)

theorem radius_energy_inc (hs : 0 ≤ s) (ht : s ≤ t) (E : ℝ) :
    radius E t ≤ radius E s+(t-s) := by
  simpa only [radius,add_comm (E^2)] using radius_increment hs ht E

theorem radius_zero (he : 0 ≤ E) : radius 0 E = E := by simp [radius,Real.sqrt_sq he]

theorem inverse_inc (hs : 0 ≤ s) (ht : s ≤ t) (he : 0 < E) (hr : 0 < R) (hE : R ≤ E) :
    2/radius s E ≤ 2/radius t E + (2*(t-s)/R)*(1/E) := by
  have hp := he.trans_le (le_radius s E)
  have hq := he.trans_le (le_radius t E)
  have hd : R*E ≤ radius s E*radius t E :=
    mul_le_mul (hE.trans (le_radius _ _)) (le_radius _ _) he.le hp.le
  have hx := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht)
  field_simp
  linarith only [hx,mul_le_mul_of_nonneg_left (radius_increment hs ht E)
    (mul_nonneg hr.le he.le)]

theorem span_bound (G : Gapped L a c h) (S : Finset (Level L a c h)) (hs : 0 ≤ s)
    (ht : s ≤ t) :
    span S t ≤ span S s ∧ span S s ≤ span S t +
      (2*(t-s)/Band.gap L a 0)*weight S 0 := by
  constructor
  · apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) G.hh.le
    exact fun i _ => div_le_div_of_nonneg_left (by norm_num)
      ((G.positive i).trans_le (le_radius s _)) (radius_mono hs ht _)
  simp only [span,spanTime,Function.comp_apply,weight,add_zero,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  apply (mul_le_mul_of_nonneg_left (inverse_inc hs ht (G.positive i) G.B.gap_pos (G.energy i))
    G.hh.le).trans_eq
  ring

theorem span_compare (B : Band L a c 0) (hs : 0 ≤ s) (ht : s ≤ t) :
    spanLimit L a c t ≤ spanLimit L a c s ∧
      spanLimit L a c s ≤ spanLimit L a c t +
        (2*(t-s)/Band.gap L a 0)*trace L a 0 := by
  constructor
  · exact le_of_tendsto_of_tendsto (span_limit B _) (span_limit B _)
      ((staged B).mono fun x hx => (span_bound hx.some x.set hs ht).1)
  exact le_of_tendsto_of_tendsto (span_limit B _)
    ((span_limit B _).add ((weight_limit B (r := 0) le_rfl).const_mul _))
    ((staged B).mono fun x hx => (span_bound hx.some x.set hs ht).2)

theorem span_zero (B : Band L a c 0) : spanLimit L a c 0 = tauReal L a := by
  rw [← trace_zero]
  apply tendsto_nhds_unique (span_limit B 0)
  apply ((weight_limit B (r := 0) le_rfl).const_mul 2).congr'
  filter_upwards [staged B] with x hx
  rw [weight,span,spanTime,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Function.comp_apply,radius_zero (hx.some.positive i).le,add_zero]; ring

end BoundaryControl.Proof.Short
