module

public import Solution.RightResponse

/-! Isolating any chosen level using larger and larger test packets at the same positive viscosity. -/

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

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}


variable {K D y z : ℝ}

theorem zero_action (L : ℝ) (a : ℝ → ℝ) : A L a 0 = P L a := by
  change (∫ x, root a 0 x ∂dx L) = P L a
  simp only [root_zero,P]

theorem isolate (G : Gapped L a c h) (H : Shift L a c b f μ)
    (hf : ∀ t ∈ Icc 0 L, 0 ≤ 1+h*f t) (hΩ : 0 < Ω) (ht : 0 ≤ T)
    (hC : 0 ≤ C) (hc : Bounded L a c b h T C) (i : Level L a c h)
    (hg : ∀ᶠ S : Finset (Level L a c h) in atTop, r ≤ gain S T Ω i.energy) :
    h^2 * i.rightFlux^2 * (leverage Ω i.energy * G.H.y 0 L) * Real.exp (r/h) ≤
      Real.exp (F b L/h) * (Real.sqrt L * (C*Real.sqrt T)) := by
  have ht' := ((signedFlux_limit G i).const_mul (h * leverage Ω i.energy)).mul_const
    (Real.exp (r/h))
  rw [show h^2 * i.rightFlux^2 * (leverage Ω i.energy * G.H.y 0 L) =
    h * leverage Ω i.energy * (h * G.H.y 0 L * i.rightFlux^2) by ring]
  apply le_of_tendsto ht'
  filter_upwards [eventually_gt_atTop i.energy,G.cofinal.eventually hg] with R hR hS
  have hi := G.mem_window.mpr hR
  apply le_trans _ ((response_single G hΩ hi T).trans (rightProbe_test G H hf hΩ ht hC hc _))
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hS G.hh.le))
    (mul_pos (mul_pos G.hh (leverage_pos hΩ (G.positive i))) (residue_sign G hi)).le

private theorem combine {p q t M : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hp : p ≤ q+r-2*t) (hy : Real.exp (q/h) ≤ K*y)
    (ht : h^2 * Real.exp (-(2*t)/h) ≤ D*z^2)
    (hb : h^2 * z^2 * y * Real.exp (r/h) ≤ M) :
    h^4 * Real.exp (p/h) ≤ D*K*M := by
  calc
    _ ≤ h^4 * Real.exp ((q+r-2*t)/h) := by gcongr
    _ = h^2 * Real.exp (r/h) * (h^2 * Real.exp (-(2*t)/h)) * Real.exp (q/h) := by
      rw [sub_eq_add_neg,add_div,add_div,Real.exp_add,Real.exp_add]
      ring
    _ ≤ h^2 * Real.exp (r/h) * (D*z^2) * (K*y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hy
        (Real.exp_pos _).le (by positivity)
    _ = D*K*(h^2*z^2*y*Real.exp (r/h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg hD hK)

theorem lower_isolation (G : Gapped L a c h) (H : Shift L a c b f μ)
    (hf : ∀ t ∈ Icc 0 L, 0 ≤ 1+h*f t) (hΩ : 0 < Ω) (ht : 0 ≤ T)
    (hC : 0 ≤ C) (hc : Bounded L a c b h T C) (i : Level L a c h)
    (hg : ∀ᶠ S : Finset (Level L a c h) in atTop, r ≤ gain S T Ω i.energy)
    (hD : 0 ≤ D) (hK : 0 < K) (hk : 1 ≤ K * leverage Ω i.energy)
    (hh : h ≤ 1) (hl : h ≤ L) (hb : ∀ x ∈ Icc 0 L, p a x ≤ M)
    (hp : s + F b L ≤ P L a + r-2*t)
    (hu : h^2 * Real.exp (-(2*t)/h) ≤ D*i.rightFlux^2) :
    h^4 * Real.exp (s/h) ≤ D*(K * G.B.lowerFactor 0 M) * (Real.sqrt L * Real.sqrt T) * C := by
  have hx := G.det_lower hh hl hb (le_refl (0:ℝ)) le_rfl
  rw [zero_action,neg_zero] at hx
  have hy : Real.exp (P L a/h) ≤ K * G.B.lowerFactor 0 M *
      (leverage Ω i.energy * G.H.y 0 L) := by
    exact ((le_mul_of_one_le_left (Real.exp_pos _).le hk).trans
      (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hk))).trans_eq (by ring)
  have hw := combine G.hh (mul_pos hK (G.B.lowerFactor_pos _ _)).le hD hp hy hu
    (isolate G H hf hΩ ht hC hc i hg)
  rw [add_div,Real.exp_add] at hw
  apply le_of_mul_le_mul_right _ (Real.exp_pos (F b L/h))
  linarith only [hw]

end BoundaryControl.Proof.Short
