module

public import Solution.PotentialJets

/-! The local square root integral as smooth boundary terms and a twice differentiable integral. -/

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


def endTerm (L : ℝ) (q : ℝ → ℝ) (E x : ℝ) :=
  primitive (q x-E) (D L q x) (D L (D L q) x)

def bulkTerm (L : ℝ) (q : ℝ → ℝ) (E x : ℝ) :=
  remainder (q x-E) (D L q x) (D L (D L q) x) (D L (D L (D L q)) x)

theorem parts (hL : 0 < L) (hq : ContDiffOn ℝ ∞ q (Icc 0 L))
    (hy : 0 ≤ y) (hz : z ≤ L) (h : y ≤ z) (hp : ∀ x ∈ Icc y z, 0 < D L q x)
    (E : ℝ) :
    (∫ x in y..z, Real.sqrt (q x-E)) =
      endTerm L q E z - endTerm L q E y + ∫ x in y..z, bulkTerm L q E x := by
  have hi := Icc_subset_Icc hy hz
  have hc := hq.continuousOn.mono hi
  have hd := d_smooth hL hq
  have he := d_smooth hL hd
  have hw := hd.continuousOn.mono hi
  have hk := he.continuousOn.mono hi
  have hg := (d_smooth hL he).continuousOn.mono hi
  have ht := twoRoot_smooth.continuous.comp_continuousOn (hc.sub (continuousOn_const (c := E)))
  have hn (x : ℝ) (hx : x ∈ Icc y z) := (hp x hx).ne'
  have h₁ : ContinuousOn (endTerm L q E) (Icc y z) :=
    ((oneRoot_cont.comp_continuousOn (hc.sub continuousOn_const)).div hw hn).add
      ((ht.mul hk).div (hw.pow 3) fun _ hx => pow_ne_zero _ (hn _ hx))
  have h₂ : ContinuousOn (bulkTerm L q E) (Icc y z) :=
    ht.mul (((continuousOn_const.mul (hk.pow 2)).div (hw.pow 4)
      (fun _ hx => pow_ne_zero _ (hn _ hx))).sub
        (hg.div (hw.pow 3) (fun _ hx => pow_ne_zero _ (hn _ hx))))
  have h₃ : ContinuousOn (fun t => Real.sqrt (q t-E)) (Icc y z) :=
    (hc.sub continuousOn_const).sqrt
  rw [← sub_eq_iff_eq_add,← intervalIntegral.integral_sub (h₃.intervalIntegrable_of_Icc h)
    (h₂.intervalIntegrable_of_Icc h)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h h₁ _
    ((h₃.sub h₂).intervalIntegrable_of_Icc h)
  intro x hx
  have hj := Ioo_subset_Ioo hy hz hx
  exact primitive_deriv (q := fun x => q x-E) ((d_at hq hj).sub_const E)
    (d_at hd hj) (d_at he hj) (hp _ (Ioo_subset_Icc_self hx))

def area2 (L y : ℝ) (a c : ℝ → ℝ) (p : ℝ × ℝ) := barrier L y (Q L a c p.1) p.2

theorem area2_eq (B : Band L a c 0) (hy : 0 ≤ y) (hz : z ≤ L) (h : y ≤ z)
    {p : ℝ × ℝ} (hp : ∀ x ∈ Icc y z, 0 < D L (Q L a c p.1) x) :
    area2 L y a c p =
      (endTerm L (Q L a c p.1) p.2 z - endTerm L (Q L a c p.1) p.2 y +
       ∫ x in y..z, bulkTerm L (Q L a c p.1) p.2 x) +
      ∫ x in z..L, Real.sqrt (Q L a c p.1 x - p.2) := by
  have hc := (((q_smooth B p.1).continuousOn).sub (continuousOn_const (c := p.2))).sqrt
  have hj := (hc.mono (Icc_subset_Icc hy hz)).intervalIntegrable_of_Icc (μ := volume) h
  have hk := (hc.mono (Icc_subset_Icc_left (hy.trans h))).intervalIntegrable_of_Icc (μ := volume) hz
  simp only [Pi.sub_apply] at hj hk
  rw [area2,barrier,← intervalIntegral.integral_add_adjacent_intervals hj hk,
    parts B.hL (q_smooth B p.1) hy hz h hp]

end BoundaryControl.Proof.Endpoint
