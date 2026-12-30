module

public import Solution.Rectangle
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Norm-preserving extension on observation data and simultaneous real Hilbert space representation. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


section Pairings
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem pairing (x y : Lp ℝ 2 μ) {v : α → ℝ} (hv : y =ᵐ[μ] v) :
    inner ℝ x y = ∫ z, x z * v z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [Real.inner_apply, hz]

theorem norm_square (y : Lp ℝ 2 μ) {v : α → ℝ} (hv : y =ᵐ[μ] v) :
    ‖y‖^2 = ∫ z, v z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, pairing y y hv]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [hz, sq]

end Pairings

section Extension
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Closure of the pairs (observable data, state to be estimated). -/
structure LinearPairs (R : E → Y → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x u y v}, R x y → R u v → R (x+u) (y+v)
  smul : ∀ (r : ℝ) {x y}, R x y → R (r • x) (r • y)

variable {R : E → Y → Prop}

def LinearPairs.domain (hr : LinearPairs R) : Submodule ℝ E where
  carrier := {x | ∃ y, R x y}
  zero_mem' := ⟨0, hr.zero⟩
  add_mem' := by
    rintro _ _ ⟨y, hy⟩ ⟨v, hv⟩
    exact ⟨y+v, hr.add hy hv⟩
  smul_mem' := by
    rintro r _ ⟨y, hy⟩
    exact ⟨r • y, hr.smul r hy⟩

/-- The norm inequality forces the observed data to determine the state, so
the desired pairing is well-defined before applying Hahn–Banach. -/
theorem LinearPairs.extend (hr : LinearPairs R) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x y, R x y → ‖y‖ ≤ C * ‖x‖) (y₀ : Y) :
    ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ C * ‖y₀‖ ∧ ∀ x y, R x y → ℓ x + inner ℝ y₀ y = 0 := by
  have unique {x y v} (h1 : R x y) (h2 : R x v) : y = v := by
    have h := hb _ _ (hr.add h1 (hr.smul (-1) h2))
    simp only [neg_one_smul, add_neg_cancel, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [sub_eq_add_neg] using h))
  let P := hr.domain
  have hp (x : P) : ∃ y, R x y := x.property
  let A : P →ₗ[ℝ] Y :=
    { toFun := fun x => (hp x).choose
      map_add' := fun x z => unique (hp (x+z)).choose_spec
        (hr.add (hp x).choose_spec (hp z).choose_spec)
      map_smul' := fun r x => unique (hp (r • x)).choose_spec
        (hr.smul r (hp x).choose_spec) }
  have ha (x : P) : R x (A x) := (hp x).choose_spec
  let f : P →ₗ[ℝ] ℝ := -((innerSL ℝ y₀).toLinearMap.comp A)
  have hf (x : P) : ‖f x‖ ≤ C * ‖y₀‖ * ‖x‖ := by
    change ‖-inner ℝ y₀ (A x)‖ ≤ _
    rw [norm_neg]
    calc
      _ ≤ ‖y₀‖ * ‖A x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y₀‖ * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hb _ _ (ha x)) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨ℓ, hℓ, hn⟩ := exists_extension_norm_eq P (f.mkContinuous _ hf)
  refine ⟨ℓ, hn.trans_le (f.mkContinuous_norm_le (mul_nonneg hC (norm_nonneg _)) hf), ?_⟩
  intro x y hy
  let z : P := ⟨x, y, hy⟩
  change ℓ z + inner ℝ y₀ y = 0
  rw [hℓ]
  change -inner ℝ y₀ (A z) + inner ℝ y₀ y = 0
  rw [unique (ha z) hy, neg_add_cancel]

end Extension

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem represent (ℓ : E →L[ℝ] ℝ) : ∃ y : E, ‖y‖ = ‖ℓ‖ ∧ ∀ x, inner ℝ y x = ℓ x :=
  ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, (InnerProductSpace.toDual ℝ E).symm.norm_map ℓ,
    fun _ => InnerProductSpace.toDual_symm_apply⟩

theorem represent_pair (ℓ : E × F →L[ℝ] ℝ) :
    ∃ y : E, ∃ f : F, ‖f‖ ≤ ‖ℓ‖ ∧ ∀ z : E × F, ℓ z = inner ℝ y z.1 + inner ℝ f z.2 := by
  obtain ⟨y, _, hy⟩ := represent (ℓ.comp (ContinuousLinearMap.inl ℝ E F))
  obtain ⟨f, hf, he⟩ := represent (ℓ.comp (ContinuousLinearMap.inr ℝ E F))
  refine ⟨y, f, ?_, ?_⟩
  · rw [hf]
    refine (ℓ.comp (ContinuousLinearMap.inr ℝ E F)).opNorm_le_bound (norm_nonneg ℓ) ?_
    intro x
    simpa [Prod.norm_def, norm_nonneg] using ℓ.le_opNorm (0,x)
  · rintro ⟨x, v⟩
    rw [hy, he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← map_add]
    simp

end Hilbert
end BoundaryControl.Proof
