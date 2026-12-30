module

public import Solution.SpectralSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Finite diagonal sums for the energy shifted by a real number. No spectral assertion is imposed on the coefficients. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

variable {z : ℝ}

def eForm (L : ℝ) (a c : ℝ → ℝ) (h z : ℝ) (u : ℝ → ℝ) :=
  form L a c h u u + z * pair L u u

def power (L : ℝ) (a c : ℝ → ℝ) (h z : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  (h * D L u x)^2 + (Q L a c h x + z) * (u x)^2

theorem power_cont (H : Medium L a c h) (hu : Smooth L u) (z : ℝ) :
    ContinuousOn (power L a c h z u) (Icc 0 L) :=
  ((continuousOn_const.mul (D_cont H.hL hu)).pow _).add
    ((H.cont.add continuousOn_const).mul (hu.continuousOn.pow 2))

theorem power_integral (H : Medium L a c h) (hu : Smooth L u) (z : ℝ) :
    (∫ x, power L a c h z u x ∂dx L) = eForm L a c h z u := by
  have hi : Integrable (fun x => u x * u x) (dx L) :=
    integrable_dx (hu.continuousOn.mul hu.continuousOn)
  rw [eForm,form,pair,← integral_const_mul,
    ← integral_add (integrable_dx (form_cont H hu hu)) (hi.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun x => by unfold power; ring)

variable (S : Finset (Level L a c h)) (d : Level L a c h → ℝ)

theorem series_norm (H : Medium L a c h) :
    pair L (series S d) (series S d) = ∑ i ∈ S, d i^2 := by
  rw [pair_series S d (series_smooth S d).continuousOn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pair_symm,pair_coord S d H hi,sq]

theorem series_eForm (H : Medium L a c h) (z : ℝ) :
    eForm L a c h z (series S d) = ∑ i ∈ S, (i.energy+z) * d i ^ 2 := by
  rw [eForm,series_energy S d H,series_norm S d H,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm

def χ (S : Finset (Level L a c h)) (z x : ℝ) := ∑ i ∈ S, h/(i.energy+z) * i.φ x ^ 2
def weight (S : Finset (Level L a c h)) (z : ℝ) := ∑ i ∈ S, h/(i.energy+z)

theorem χ_zero (x : ℝ) : χ S 0 x = diag S x := by simp [χ,diag]
theorem weight_zero : weight S 0 = mass S := by simp [weight,mass]

theorem χ_cont (z : ℝ) : ContinuousOn (χ S z) (Icc 0 L) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (i.cont.pow 2)

theorem χ_integral (z : ℝ) : (∫ x, χ S z x ∂dx L) = weight S z := by
  have hi (i : Level L a c h) (_ : i ∈ S) :
      Integrable (fun x => h/(i.energy+z) * i.φ x ^ 2) (dx L) :=
    (integrable_dx (i.cont.pow 2)).const_mul _
  unfold χ weight
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  simp only [sq]
  exact (congrArg (h / (i.energy+z) * ·) i.norm).trans (mul_one _)

theorem χ_test (H : Medium L a c h) (hp : ∀ i : Level L a c h, 0 < i.energy + z)
    (x : ℝ) :
    ∃ u : ℝ → ℝ, Smooth L u ∧ u 0 = 0 ∧ u L = 0 ∧
      u x = χ S z x ∧ eForm L a c h z u = h * χ S z x := by
  let d := fun i : Level L a c h => h / (i.energy + z) * i.φ x
  refine ⟨series S d,series_smooth S d,series_left S d,series_right S d,?_,?_⟩
  · exact Finset.sum_congr rfl fun i _ => by unfold d; ring
  · rw [series_eForm S d H,χ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have := hp i
    unfold d
    field_simp

theorem χ_nonneg (hh : 0 < h) (hp : ∀ i : Level L a c h, 0 < i.energy+z)
    (x : ℝ) : 0 ≤ χ S z x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg hh.le (hp i).le) (sq_nonneg _)

theorem weight_mono {R : Finset (Level L a c h)} (hs : S ⊆ R)
    (hh : 0 < h) (hp : ∀ i : Level L a c h, 0 < i.energy+z) : weight S z ≤ weight R z :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => div_nonneg hh.le (hp i).le

theorem weight_anti {z' : ℝ} (hz : z ≤ z') (hh : 0 < h)
    (hp : ∀ i : Level L a c h, 0 < i.energy+z) : weight S z' ≤ weight S z :=
  Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left hh.le (hp i) (add_le_add_right hz _)

end BoundaryControl.Proof.Spectrum
