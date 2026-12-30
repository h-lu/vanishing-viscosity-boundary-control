module

public import Solution.Expansion

/-! Extending energy inequalities for eigenfunctions to every smooth Dirichlet test in the continuous problem. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

open Dirichlet

theorem form_eq (a c : ℝ → ℝ) (h : ℝ) (he : EqOn u v (Icc 0 L)) :
    form L a c h u u = form L a c h v v := by
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with x hx
  rw [D,D,derivWithin_congr he (he hx),he hx]

theorem form_sol (H : Medium L a c h) (f : Data L) :
    form L a c h (solution f) (solution f) = h^2 * inner ℝ (green H.hL f) f +
      inner ℝ (green H.hL f) (mult H.cont (green H.hL f)) := by
  have hs : Integrable (fun x => Dirichlet.slope f x * Dirichlet.slope f x) (dx L) :=
    integrable_dx ((slope_cont H.hL f).mul (slope_cont H.hL f))
  rw [green_inner,← integral_const_mul,L2.inner_def,← integral_add (hs.const_mul _)
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [ae_Icc L,green_ae H.hL f,mult_ae H.cont (green H.hL f)] with x hx he hf
  rw [D,(solution_deriv H.hL _ hx).derivWithin (uniqueDiffOn_Icc H.hL _ hx),
    Real.inner_apply,hf,he]
  ring

theorem form_sol_cont (H : Medium L a c h) :
    Continuous fun f : Data L => form L a c h (solution f) (solution f) := by
  simp_rw [form_sol H]
  exact (continuous_const.mul ((green H.hL).continuous.inner continuous_id)).add
    ((green H.hL).continuous.inner ((mult H.cont).continuous.comp (green H.hL).continuous))

theorem point_cont (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    Continuous fun f : Data L => solution f x :=
  ((liftLinear hL).mkContinuous _ (lift_bound hL)).continuous.eval_const (⟨x,hx⟩ : Icc 0 L)

theorem packet_repr (H : Medium L a c h) {U : Potential L} {f : Data L}
    (hf : f ∈ packets U a c h) :
    ∃ S : Finset (Level L a c h), ∃ d, EqOn (solution (U.pre f)) (series S d) (Icc 0 L) := by
  obtain ⟨z,hz⟩ := hf
  obtain ⟨S,hs⟩ := (modes_expand H z).exists
  refine ⟨S,_, EqOn.trans ?_ hs⟩
  intro x hx
  have he := hz hx
  simp only [Modes.state,adjoint,mul_zero,zero_div,Real.exp_zero,one_mul,gauge] at he
  exact (mul_left_cancel₀ (Real.exp_ne_zero _) he).symm

/-- Closed inequalities involving energy and a continuous observable need only
be checked on finite normalized sums. -/
theorem extend_form (H : Medium L a c h) (A : (ℝ → ℝ) → ℝ)
    (he : ∀ {u v}, EqOn u v (Icc 0 L) → A u = A v)
    (hc : Continuous (fun f : Data L => A (solution f))) {C : ℝ}
    (hS : ∀ (S : Finset (Level L a c h)) d, A (series S d) ≤
      C * form L a c h (series S d) (series S d))
    (hu : Smooth L u) (hl : u 0 = 0) (hr : u L = 0) :
    A u ≤ C * form L a c h u u := by
  obtain ⟨U,σ,hs⟩ := exists_shift H.hL H.ha H.hc H.hh
  obtain ⟨f,hf⟩ := sol_surj H.hL hu hl hr
  have hc' : Continuous (fun g : Data L =>
      C * form L a c h (solution (U.pre g)) (solution (U.pre g))) :=
    continuous_const.mul ((form_sol_cont H).comp U.pre.continuous)
  have hall (g : Data L) (hg : g ∈ (packets U a c h : Set (Data L))) :
      A (solution (U.pre g)) ≤ C * form L a c h (solution (U.pre g)) (solution (U.pre g)) := by
    obtain ⟨S,d,hd⟩ := packet_repr H hg
    rw [he hd,form_eq _ _ _ hd]
    exact hS S d
  have hn := le_on_closure hall (hc.comp U.pre.continuous).continuousOn hc'.continuousOn
    (packets_dense hs (f + mult U.cont (green H.hL f)))
  rwa [U.pre_add,he hf,form_eq _ _ _ hf] at hn

variable (S : Finset (Level L a c h))

def diag (S : Finset (Level L a c h)) (x : ℝ) :=
  ∑ i ∈ S, h / i.energy * i.φ x ^ 2

def mass (S : Finset (Level L a c h)) := ∑ i ∈ S, h / i.energy

theorem diag_cont : ContinuousOn (diag S) (Icc 0 L) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (i.cont.pow 2)

theorem diag_mass : (∫ x, diag S x ∂dx L) = mass S := by
  have hi (i : Level L a c h) (_ : i ∈ S) :
      Integrable (fun x => h/i.energy * i.φ x ^ 2) (dx L) :=
    (integrable_dx (i.cont.pow 2)).const_mul _
  unfold diag mass
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  simp only [sq]
  exact (congrArg (h / i.energy * ·) i.norm).trans (mul_one _)

theorem diag_eval (H : Medium L a c h) (hp : ∀ i : Level L a c h, 0 < i.energy)
    (x : ℝ) (d : Level L a c h → ℝ) :
    h * series S d x ^ 2 ≤ diag S x * form L a c h (series S d) (series S d) := by
  rw [series_energy S d H,series]
  have hi := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => i.φ x / Real.sqrt i.energy) (fun i => d i * Real.sqrt i.energy)
  have h₁ (i : Level L a c h) : i.φ x / Real.sqrt i.energy * (d i * Real.sqrt i.energy) =
      d i * i.φ x := by
    have := Real.sqrt_ne_zero'.mpr (hp i)
    field_simp
  have h₂ (i : Level L a c h) : (d i * Real.sqrt i.energy)^2 = i.energy * d i ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (hp i).le,mul_comm]
  simp only [h₁,h₂] at hi
  apply le_trans (mul_le_mul_of_nonneg_left hi H.hh.le)
  rw [← mul_assoc]
  apply le_of_eq
  congr 1
  rw [Finset.mul_sum,diag]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow,Real.sq_sqrt (hp i).le]
  ring

theorem diag_gt (H : Medium L a c h) (hp : ∀ i : Level L a c h, 0 < i.energy)
    (hx : x ∈ Icc 0 L) {r : ℝ} (hu : Smooth L u) (hl : u 0 = 0) (hr : u L = 0)
    (hc : r * form L a c h u u < h * u x ^ 2) :
    ∃ S : Finset (Level L a c h), r < diag S x := by
  by_contra! hn
  apply hc.not_ge
  refine extend_form H (fun v => h * v x ^ 2) (fun he => by rw [he hx])
    (continuous_const.mul ((point_cont H.hL hx).pow 2)) (fun S d =>
      (diag_eval S H hp x d).trans ?_) hu hl hr
  apply mul_le_mul_of_nonneg_right (hn S)
  rw [series_energy S d H]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)

end BoundaryControl.Proof.Spectrum
