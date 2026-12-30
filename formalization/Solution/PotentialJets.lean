module

public import Solution.RootPrimitives

/-! Joint spatial and viscosity regularity of the potential and its one-sided derivatives. -/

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


def jet (L : ℝ) (u : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => u
  | n+1 => D L (jet L u n)

theorem jet_smooth (hL : 0 < L) (hu : ContDiffOn ℝ ∞ u (Icc 0 L)) (n : ℕ) :
    ContDiffOn ℝ ∞ (jet L u n) (Icc 0 L) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact d_smooth hL ih

variable (B : Band L a c 0)
include B


theorem q_smooth (h : ℝ) : ContDiffOn ℝ ∞ (Q L a c h) (Icc 0 L) :=
  (V_smooth B.ha).add (contDiffOn_const.mul (W_smooth B.hL B.ha B.hc))

theorem jet_formula (h : ℝ) (n : ℕ) (hx : x ∈ Icc 0 L) :
    jet L (Q L a c h) n x = jet L (V a) n x + h * jet L (W L a c) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have H : EqOn (jet L (Q L a c h) n)
        (jet L (V a) n + fun t => h * jet L (W L a c) n t) (Icc 0 L) := fun _ ht => ih ht
    have h₁ := jet_smooth B.hL (V_smooth B.ha) n
    have h₂ := jet_smooth B.hL (W_smooth B.hL B.ha B.hc) n
    simp only [jet,D]
    rw [derivWithin_congr H (H hx),derivWithin_add (h₁.differentiableOn (by simp) _ hx)
      ((h₂.differentiableOn (by simp) _ hx).const_mul h),derivWithin_const_mul_field]

theorem q_deriv (h : ℝ) (hx : x ∈ Icc 0 L) :
    D L (Q L a c h) x = D L (V a) x + h*D L (W L a c) x :=
  jet_formula B h 1 hx

theorem q_second (h : ℝ) (hx : x ∈ Icc 0 L) :
    D L (D L (Q L a c h)) x = D L (D L (V a)) x + h*D L (D L (W L a c)) x :=
  jet_formula B h 2 hx

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}

theorem jet_joint (n : ℕ) {α β : X → ℝ} (ha : ContDiffOn ℝ 2 α U) (hb : ContDiffOn ℝ 2 β U)
    (hi : MapsTo β U (Icc 0 L)) :
    ContDiffOn ℝ 2 (fun t => jet L (Q L a c (α t)) n (β t)) U := by
  have h₁ := (jet_smooth B.hL (V_smooth B.ha) n).of_le (show (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞):ℕ∞ω) by simp)
  have h₂ := (jet_smooth B.hL (W_smooth B.hL B.ha B.hc) n).of_le
    (show (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞):ℕ∞ω) by simp)
  exact ((h₁.comp hb hi).add (ha.mul (h₂.comp hb hi))).congr
    fun t ht => jet_formula B _ _ (hi ht)

theorem q_joint {α β : X → ℝ} (ha : ContDiffOn ℝ 2 α U) (hb : ContDiffOn ℝ 2 β U)
    (hi : MapsTo β U (Icc 0 L)) :
    ContDiffOn ℝ 2 (fun t => Q L a c (α t) (β t)) U :=
  jet_joint B 0 ha hb hi

end BoundaryControl.Proof.Endpoint
