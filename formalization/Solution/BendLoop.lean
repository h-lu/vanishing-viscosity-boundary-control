module

public import Solution.BendPrimitive

/-! The hyperbolic contour identity from the jump of the complex logarithm across its cut. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}

namespace Bend


variable {p m : ℝ → ℂ}

theorem integrable (hf : DifferentiableOn ℂ f domain) (hp : Continuous p) (hm : Continuous m)
    (hs : ∀ t, p t ∈ domain) (hn : ∀ t ∈ uIcc (-R) R, (E:ℂ) ≠ p t) :
    IntervalIntegrable (fun t => m t * (f (p t)/((E:ℂ)-p t))) volume (-R) R :=
  ContinuousOn.intervalIntegrable (hm.continuousOn.mul ((hf.continuousOn.comp
    hp.continuousOn (fun t _ => hs t)).div (continuousOn_const.sub hp.continuousOn)
    (fun t ht => sub_ne_zero.mpr (hn t ht))))

theorem formula {σ : ℂ} (hf : DifferentiableOn ℂ f domain) (hp : Continuous p)
    (hm : Continuous m) (hder : ∀ t, HasDerivAt p (m t) t) (hs : ∀ t, p t ∈ domain)
    (hg : ∀ t ∈ uIcc (-R) R, HasDerivAt g (dslope f (↑E) (p t)) (p t))
    (hc : ∀ t ∈ uIcc (-R) R, σ * (↑E - p t) ∈ slitPlane) :
    (∫ t in -R..R, m t * (f (p t)/((E:ℂ)-p t))) =
      (-g (p R)-f E*log (σ*(↑E-p R)))-(-g (p (-R))-f E*log (σ*(↑E-p (-R)))) := by
  have hn (t) (ht : t ∈ uIcc (-R) R) : (E:ℂ) ≠ p t :=
    sub_ne_zero.mp (right_ne_zero_of_mul (slitPlane_ne_zero (hc _ ht)))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -g (p t) - f E * log (σ * (↑E - p t))) ?_
    (integrable hf hp hm hs hn)
  intro t ht
  have hσ := left_ne_zero_of_mul (slitPlane_ne_zero (hc t ht))
  have hne := hn t ht
  have ht' := hder t
  have hd := ((hg _ ht).comp t ht').neg.sub
    ((((ht'.const_sub (↑E:ℂ)).const_mul σ).clog_real (hc _ ht)).const_mul (f E))
  convert hd using 1
  · rfl
  rw [dslope_of_ne _ hne.symm,slope_def_field,← neg_sub (↑E:ℂ) (p t)]
  have := sub_ne_zero.mpr hne
  field_simp
  ring

theorem loop (hf : DifferentiableOn ℂ f domain) (hd : 1 < d) (he : d < E) (hr : E < R) :
    along d R (fun z => f z / (↑E-z)) - close d R (fun z => f z / (↑E-z)) =
      Contour.residue * f E := by
  have hd' := zero_lt_one.trans hd
  have hR := (hd'.trans he).trans hr
  obtain ⟨g,hg,hg'⟩ := common_dslope hd hf E R hR.le
  have ha := formula (σ := 1) hf (path_cont d) (tangent_cont hd') (derivative hd')
    (inside hd) hg (fun t _ => by rw [one_mul]; exact path_slit hd' he t)
  have hc := formula (σ := -1) (m := fun _ => I) (p := wallPath d R) hf
    (Contour.path_cont _ _) continuous_const (Contour.path_deriv _ _) (on_wall hd R) hg'
    (fun t _ => by rw [mem_slitPlane_iff,neg_one_mul,neg_sub]; left
                   simpa using sub_pos.mpr (hr.trans_le (le_radius d R)))
  have hup : 0 < (path d R - ↑E).im := by simp [hR]
  have hlo : (path d (-R) - ↑E).im < 0 := by simp [hR]
  rw [along,close,ha,hc,(wall_end d R).1,(wall_end d R).2]
  simp only [one_mul,neg_one_mul,neg_sub]
  rw [← neg_sub (path d R) (↑E),← neg_sub (path d (-R)) (↑E),
    jump_upper hup,jump_lower hlo,Contour.residue]
  ring

end Bend

end BoundaryControl.Proof.Short
