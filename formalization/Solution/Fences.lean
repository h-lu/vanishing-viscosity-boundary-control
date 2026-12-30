module

public import Solution.BoxLoop

/-! Closing three sides of a large half-square with a first-order decay estimate. -/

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


def HalfTail (p : ℂ → Prop) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in infinity, p z → ‖z‖*‖f z‖ ≤ C

theorem quotient_bound (hc : 0 < C) (hr : 0 < R) (he : 0 < E) (he' : 2*E ≤ R)
    (hz : R ≤ ‖z‖) (hf : ‖z‖*‖f z‖ ≤ C) :
    ‖f z/((E:ℂ)-z)‖ ≤ (C/R)/(R/2) := by
  have hq : R/2 ≤ ‖(E:ℂ)-z‖ := by
    have hn := norm_le_norm_sub_add z (↑E:ℂ)
    rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hn
    linarith
  rw [norm_div]
  exact div_le_div₀ (by positivity) ((le_div_iff₀' hr).mpr
    ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans hf)) (by positivity) hq

theorem fence_bound (hc : 0 < C) (hr : 0 < R) (he : 0 < E) (he' : 2*E ≤ R) (hx : |X| = R)
    (hf : ∀ z, z.re ∈ uIcc 0 X → R ≤ ‖z‖ → ‖z‖*‖f z‖ ≤ C) :
    ‖fence X R (fun z => f z / (↑E-z))‖ ≤ 8*C/R := by
  let g := fun z => f z / (↑E-z)
  have hd (v : ℝ) (hv : |v| = R) : ‖across v X g‖ ≤ 2*C/R := by
    have hb (t : ℝ) (ht : t ∈ uIoc 0 X) :
        ‖(1:ℂ)*g (path (I*v) 1 t)‖ ≤ (C/R)/(R/2) := by
      have hp : R ≤ ‖path (I*v) 1 t‖ := by
        apply le_trans _ (abs_im_le_norm _)
        simp [path,hv]
      rw [one_mul]
      exact quotient_bound hc hr he he' hp (hf _ (by simpa [path] using uIoc_subset_uIcc ht) hp)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq
    rw [sub_zero,hx]
    field_simp
  have hv : ‖arc X I (-R) R g‖ ≤ 4*C/R := by
    have hb (t : ℝ) (_ : t ∈ uIoc (-R) R) :
        ‖I*g (path X I t)‖ ≤ (C/R)/(R/2) := by
      have hp : R ≤ ‖path X I t‖ := by
        apply le_trans _ (abs_re_le_norm _)
        simp [path,hx]
      rw [norm_mul,norm_I,one_mul]
      exact quotient_bound hc hr he he' hp (hf _ (by simp [path]) hp)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq
    rw [abs_of_pos (by linarith : 0 < R - -R)]
    field_simp
    ring
  apply (norm_sub_le _ _).trans
  change ‖across R X g-across (-R) X g‖ + ‖arc X I (-R) R g‖ ≤ _
  apply (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hd R (abs_of_pos hr)) (hd (-R) (by simp [abs_of_pos hr])))) hv).trans_eq
  ring

theorem fence_zero {B : ℝ → ℝ} {p : ℂ → Prop} (he : 0 < E) (hf : HalfTail p f)
    (hx : ∀ R > 0, |B R| = R) (hp : ∀ R > 0, ∀ z : ℂ, z.re ∈ uIcc 0 (B R) → p z) :
    Tendsto (fun R => fence (B R) R (fun z => f z / (↑E-z))) atTop (𝓝 0) := by
  obtain ⟨C,hc,hf⟩ := hf
  obtain ⟨r,hr⟩ := far hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 8*C)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (2*E)] with R hR hR'
  have hv : 0 < R := by linarith
  apply fence_bound hc hv he hR' (hx R hv)
  exact fun z hz h => hr z (hR.trans h) (hp R hv z hz)

end BoundaryControl.Proof.Short
