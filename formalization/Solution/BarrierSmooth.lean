module

public import Solution.BarrierParts

/-! Joint C² dependence on viscosity and energy at a simple turning interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}


theorem parametric {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ → ℝ} {U : Set X} (ho : IsOpen U) (h : y ≤ z)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ Icc y z)) :
    ContDiffOn ℝ 2 (fun p => ∫ x in y..z, f p x) U := by
  simp only [intervalIntegral.integral_of_le h]
  exact ContDiffOn.parametric_integral (f := f) (n := 2) ho isCompact_Icc Ioc_subset_Icc_self
    hf (measure_Ioc_lt_top.ne)

variable {U : Set (ℝ × ℝ)}
variable (B : Band L a c 0)
include B


theorem bulk_smooth (ho : IsOpen U) (hy : 0 ≤ y) (hz : z ≤ L) (h : y ≤ z)
    (hp : ∀ p ∈ U, ∀ x ∈ Icc y z, 0 < D L (Q L a c p.1) x) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => ∫ x in y..z, bulkTerm L (Q L a c p.1) p.2 x) U := by
  apply parametric (f := fun p x => bulkTerm L (Q L a c p.1) p.2 x) ho h
  have h₁ (n : ℕ) : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × ℝ => jet L (Q L a c p.1.1) n p.2) (U ×ˢ Icc y z) :=
    jet_joint B n contDiffOn_fst.fst contDiffOn_snd (fun _ hx => Icc_subset_Icc hy hz hx.2)
  have h₂ (n : ℕ) (p : (ℝ × ℝ) × ℝ) (h : p ∈ U ×ˢ Icc y z) :
      (jet L (Q L a c p.1.1) 1 p.2)^n ≠ 0 := pow_ne_zero _ (hp p.1 h.1 p.2 h.2).ne'
  exact (twoRoot_smooth.comp_contDiffOn ((h₁ 0).sub contDiffOn_fst.snd)).mul
    (((contDiffOn_const.mul ((h₁ 2).pow 2)).div ((h₁ 1).pow 4) (h₂ 4)).sub
      ((h₁ 3).div ((h₁ 1).pow 3) (h₂ 3)))

theorem end_smooth (hx : x ∈ Icc 0 L)
    (hp : ∀ p ∈ U, 0 < D L (Q L a c p.1) x)
    (hs : (∀ p ∈ U, Q L a c p.1 x < p.2) ∨ (∀ p ∈ U, p.2 < Q L a c p.1 x)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => endTerm L (Q L a c p.1) p.2 x) U := by
  have h₁ (n : ℕ) : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => jet L (Q L a c p.1) n x) U :=
    jet_joint B n contDiffOn_fst contDiffOn_const (fun _ _ => hx)
  have h₂ := (h₁ 0).sub contDiffOn_snd
  have h₃ : ContDiffOn ℝ 2 (oneRoot ∘ fun p : ℝ × ℝ => Q L a c p.1 x-p.2) U := by
    rcases hs with hs|hs
    · exact oneRoot_smooth.comp h₂ (fun _ h => sub_neg.mpr (hs _ h))
    exact oneRoot_positive.comp h₂ (fun _ h => sub_pos.mpr (hs _ h))
  exact (h₃.div (h₁ 1) (fun _ h => (hp _ h).ne')).add
    (((twoRoot_smooth.comp_contDiffOn h₂).mul (h₁ 2)).div ((h₁ 1).pow 3)
      fun _ h => pow_ne_zero _ (hp _ h).ne')

theorem area_smooth (ho : IsOpen U) (hy : 0 ≤ y) (hz : z ≤ L) (h : y ≤ z)
    (hp : ∀ p ∈ U, ∀ x ∈ Icc y z, 0 < D L (Q L a c p.1) x)
    (hl : ∀ p ∈ U, Q L a c p.1 y < p.2)
    (hr : ∀ p ∈ U, ∀ x ∈ Icc z L, p.2 < Q L a c p.1 x) :
    ContDiffOn ℝ 2 (area2 L y a c) U := by
  have he : ContDiffOn ℝ 2 (fun p : ℝ × ℝ =>
      ∫ x in z..L, Real.sqrt (Q L a c p.1 x-p.2)) U := by
    apply parametric (f := fun p x => Real.sqrt (Q L a c p.1 x-p.2)) ho hz
    have hj : MapsTo Prod.snd (U ×ˢ Icc z L) (Icc 0 L) :=
      fun _ ht => Icc_subset_Icc_left (hy.trans h) ht.2
    exact ((q_joint B contDiffOn_fst.fst contDiffOn_snd hj).sub contDiffOn_fst.snd).sqrt
      (fun _ ht => (sub_pos.mpr (hr _ ht.1 _ ht.2)).ne')
  have h₁ := end_smooth B ⟨hy,h.trans hz⟩ (fun p h' => hp p h' y (left_mem_Icc.mpr h))
    (Or.inl hl)
  have h₂ := end_smooth B ⟨hy.trans h,hz⟩ (fun p h' => hp p h' z (right_mem_Icc.mpr h))
    (Or.inr fun p h' => hr p h' z (left_mem_Icc.mpr hz))
  exact (((h₂.sub h₁).add (bulk_smooth B ho hy hz h hp)).add he).congr
    fun _ ht => area2_eq B hy hz h (hp _ ht)

end BoundaryControl.Proof.Endpoint
