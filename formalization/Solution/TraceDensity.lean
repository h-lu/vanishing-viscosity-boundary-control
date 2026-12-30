module

public import Solution.TraceFunctional
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! From resolvents to continuous functions of reciprocal energy by differences and polynomial approximation. -/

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


def moment (n : ℕ) (r x : ℝ) := x^n / (1+r*x)

theorem moment_base (B : Band L a c 0) (hr : 0 ≤ r) :
    Converges L a c (moment 0 r) := by
  refine ⟨_,(weight_limit B hr).congr' ?_⟩
  filter_upwards [staged B] with x hx
  obtain ⟨G⟩ := hx
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := G.positive i
  rw [moment,pow_zero]
  field_simp

theorem moment_step (B : Band L a c 0) (n : ℕ)
    (h : ∀ r, 0 ≤ r → Converges L a c (moment n r)) (hr : 0 < r) :
    Converges L a c (moment (n+1) r) := by
  refine (((h 0 le_rfl).diff (h r hr.le)).scale r⁻¹).same B ?_
  intro x hx
  have hp := hx.1
  have hv : 0 < 1+r*x := by positivity
  simp only [moment,zero_mul,add_zero,div_one,pow_succ]
  field_simp
  ring

theorem moment_all (B : Band L a c 0) (n : ℕ) :
    ∀ r, 0 ≤ r → Converges L a c (moment n r) := by
  induction n with
  | zero => exact fun _ hr => moment_base B hr
  | succ n ih =>
    intro r hr
    rcases hr.eq_or_lt with hr|hr
    · subst r
      apply approximable B
      intro ε hε
      let M := (Band.gap L a 0)⁻¹
      have hm : 0 < M := inv_pos.mpr B.gap_pos
      let s := ε/M^(n+2)
      have hs : 0 < s := div_pos hε (by positivity)
      refine ⟨moment (n+1) s,moment_step B n ih hs,?_⟩
      intro y hy
      have hy' := hy.1
      have hv : 0 < 1+s*y := by positivity
      have he : moment (n+1) s y - moment (n+1) 0 y = -(s*y^(n+2)/(1+s*y)) := by
        rw [moment,moment,zero_mul,add_zero,div_one,pow_succ _ (n+1)]
        field_simp
        ring
      rw [he,abs_neg,abs_of_nonneg (by positivity : 0 ≤ s*y^(n+2)/(1+s*y))]
      apply (div_le_self (by positivity) (le_add_of_nonneg_right
        (mul_nonneg hs.le hy'))).trans
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy' (show y ≤ M from hy.2) _) hs.le).trans
      exact (div_mul_cancel₀ ε (pow_pos hm _).ne').le
    exact moment_step B n ih hr

theorem converges_poly (B : Band L a c 0) (p : Polynomial ℝ) :
    Converges L a c (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.plus hq
  | monomial n r =>
    simpa only [Polynomial.eval_monomial,moment,zero_mul,add_zero,div_one] using
      (moment_all B n 0 le_rfl).scale r

theorem converges_cont (B : Band L a c 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (range L a)) : Converges L a c f := by
  apply approximable B
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf _ hε
  exact ⟨_,converges_poly B p,fun y hy => (hp y hy).le⟩

end BoundaryControl.Proof.Short
