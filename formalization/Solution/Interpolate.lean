module

public import Solution.Duration

/-! The finite signed sum criterion, retaining cancellations between levels before taking the norm. -/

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


open scoped Classical
variable {p : ι → ℂ}

def fractions (S : Finset ι) (w : ι → ℝ) (p : ι → ℂ) (z : ℂ) :=
  ∑ i ∈ S, p i / ((w i:ℂ)-z)

def interpolate (S : Finset ι) (w : ι → ℝ) (p : ι → ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  f z * ∑ i ∈ S, p i * den (S.erase i) w z

theorem interpolate_away (hn : ∀ i ∈ S, (w i:ℂ) ≠ z) :
    interpolate S w p f z = den S w z * f z * fractions S w p z := by
  rw [interpolate,fractions,mul_comm (den _ _ _),mul_assoc,Finset.mul_sum (a := den S w z)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [den_erase hi]
  have := sub_ne_zero.mpr (hn i hi)
  field_simp

theorem interpolate_at (hi : i ∈ S) :
    interpolate S w p f (w i) = f (w i) * (p i * den (S.erase i) w (w i)) := by
  rw [interpolate,Finset.sum_eq_single_of_mem i hi]
  intro j _ hj
  rw [den_at (Finset.mem_erase.mpr ⟨hj.symm,hi⟩),mul_zero]

theorem interpolate_entire (hf : Differentiable ℂ f) :
    Differentiable ℂ (interpolate S w p f) := by
  have hd (i : ι) := den_entire (S.erase i) w
  unfold interpolate
  fun_prop

theorem fractions_zero (S : Finset ι) (w : ι → ℝ) (p : ι → ℂ) :
    Tendsto (fractions S w p) infinity (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum
    (f := fun i (z : ℂ) => p i / ((w i:ℂ)-z)) S (fun i _ => partial_limit _ _)

theorem Transfer.centered (H : Transfer S w s C f) {B : ℝ} (hw : ∀ i ∈ S, 0 < w i)
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hx : ∀ z : ℂ, z.re = 0 → ‖fractions S w p z‖ ≤ B) :
    Centered s (C*B) (interpolate S w p f) := by
  obtain ⟨hf,⟨K,hK,hg⟩,hd⟩ := H
  refine ⟨interpolate_entire hf,mul_nonneg hc hb,?_,K,hK,?_⟩
  · intro z hz
    have hn (i : ι) (hi : i ∈ S) : (w i:ℂ) ≠ z :=
      fun h => (hw i hi).ne (hz.symm.trans (congrArg re h.symm))
    rw [interpolate_away hn,norm_mul]
    exact mul_le_mul (hd z hz) (hx z hz) (norm_nonneg _) hc
  filter_upwards [outside S w,(fractions_zero S w p).norm.eventually_le_const
    (by simp : ‖(0:ℂ)‖ < 1)] with z hn hz
  rw [interpolate_away hn.1,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (hg z)

theorem Transfer.estimate (H : Transfer S w s C f) {B : ℝ} (hw : ∀ i ∈ S, 0 < w i)
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hx : ∀ z : ℂ, z.re = 0 → ‖fractions S w p z‖ ≤ B) (hh : 0 < h)
    (ht : 0 ≤ T) (hT : 2*s+2 ≤ T/h) (b : ι → ℝ)
    (hv : ∀ i ∈ S, damp s (w i) * (f (w i) * (p i * den (S.erase i) w (w i))) *
      smooth (w i)^2 = g (w i)) :
    ‖∑ i ∈ S, (b i:ℂ) * g (w i)‖ ≤ 8*(C*B)*(Real.sqrt T*observed S w b h T/h) := by
  apply le_trans _ (((H.centered hw hc hb hx).test hT).estimate hw hh b ht)
  apply le_of_eq
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [mollify,interpolate_at hi,hv i hi]

end BoundaryControl.Proof.Short
