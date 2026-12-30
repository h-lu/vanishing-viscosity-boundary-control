module

public import Solution.Response

/-! The exact weighted integral of the response. The full half-line integral detects the product at the selected real tilt. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}


def weighted (S : Finset (Level L a c h)) (i : Level L a c h) (r d t : ℝ) :=
  Real.exp (d*t/h) * response S i r t

theorem weighted_eq (S : Finset (Level L a c h)) (i : Level L a c h) (r d t : ℝ) :
    weighted S i r d t = ∑ j ∈ insert i S,
      (probe S i j / (j.rate+r)) * Real.exp ((d/h-j.rate)*t) := by
  rw [weighted,response,sample,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show (d/h-j.rate)*t = d*t/h + -j.rate*t by ring,Real.exp_add]
  ring

theorem weighted_integrable (hh : 0 < h) (r : ℝ) (he : ∀ j ∈ insert i S, d < j.energy) :
    IntegrableOn (weighted S i r d) (Ioi 0) volume := by
  simp_rw [IntegrableOn,show weighted S i r d = _ from funext (weighted_eq S i r d)]
  exact integrable_finsetSum _ fun j hj =>
    Integrable.const_mul (integrableOn_exp_mul_Ioi (sub_neg.mpr
      ((div_lt_div_iff_of_pos_right hh).mpr (he j hj))) _) _

theorem weighted_integral (hh : 0 < h) (hd : 0 < d) (hr : 0 < r)
    (he : ∀ j ∈ insert i S, d < j.energy) :
    (d/h+r) * (∫ t in Ioi (0:ℝ), weighted S i r d t) =
      transform S i (-(d/h)) - transform S i r := by
  simp_rw [weighted_eq]
  have hi (j : Level L a c h) (hj : j ∈ insert i S) :
      Integrable (fun t => (probe S i j / (j.rate+r)) * Real.exp ((d/h-j.rate)*t))
        (volume.restrict (Ioi (0:ℝ))) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (sub_neg.mpr
      ((div_lt_div_iff_of_pos_right hh).mpr (he j hj))) _) _
  rw [integral_finsetSum _ hi,Finset.mul_sum,transform,transform,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have ht : d/h < j.rate := (div_lt_div_iff_of_pos_right hh).mpr (he j hj)
  have hj' := (div_pos hd hh).trans ht
  have hn := sub_pos.mpr ht
  rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr ht),mul_zero,Real.exp_zero,
    ← sub_eq_add_neg,show d/h-j.rate = -(j.rate-d/h) by ring]
  generalize d/h = z at hn ⊢
  field_simp
  ring

variable (G : Gapped L a c h)
include G

theorem transform_bound (hi : i ∉ S) (hr : 0 < r) :
    transform S i r ≤ 1/(i.rate+r) := by
  have hp (j : Level L a c h) := div_pos (G.positive j) G.hh
  rw [transform_eq G hi (fun j _ => add_pos (hp j) hr)]
  apply div_le_div_of_nonneg_right _ (add_pos (hp i) hr).le
  apply (le_abs_self _).trans
  rw [product,Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  have hj : 0 < j.rate := hp j
  rw [factor,abs_div,abs_of_pos (add_pos hj hr),div_le_one (add_pos hj hr)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem integral_lower (hi : i ∉ S) (hd : 0 < d) (hr : 0 < r)
    (he : ∀ j ∈ insert i S, d < j.energy) :
    h^2 * amplitude S d ≤
      (i.energy-d)*(d+h*r)*(∫ t in Ioi (0:ℝ), weighted S i r d t) + h^2 := by
  have hh := G.hh
  have hn := he i (Finset.mem_insert_self _ _)
  have ht : 0 < i.rate-d/h := freq_pos hh hn
  have hp : 0 < i.rate := div_pos (G.positive _) hh
  have hx := weighted_integral hh hd hr he
  rw [transform_tilt G hi hd.le he] at hx
  have hv : (i.rate-d/h)*(d/h+r)*(∫ t in Ioi (0:ℝ), weighted S i r d t) =
      amplitude S d - (i.rate-d/h)*transform S i r := by
    rw [mul_assoc,hx,mul_sub,mul_div_cancel₀ _ ht.ne']
  have hu : (i.rate-d/h)*transform S i r ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (transform_bound G hi hr) ht.le).trans
    rw [mul_one_div,div_le_one (add_pos hp hr)]
    linarith [div_pos hd hh]
  have hy : (i.energy-d)*(d+h*r) = h^2*((i.rate-d/h)*(d/h+r)) := by
    rw [Level.rate]
    field_simp
  rw [hy,mul_assoc (h^2),hv]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg h)]

end BoundaryControl.Proof.Spectrum.Forward
