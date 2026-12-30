module

public import Solution.Volterra

/-! Locally uniform convergence and entire spectral dependence of the fundamental solution. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Volterra

variable {L R : ℝ} (hL : 0 < L) (h : ℝ) (q : Curve L)

def step (z : ℂ) (w : State L) : State L :=
  (K hL ((h:ℂ)⁻¹ • w.2),K hL (((h:ℂ)⁻¹ • (q - z • (1:Curve L))) * w.1))

def term : ℕ → ℂ → State L
  | 0 => fun _ => (0,1)
  | n+1 => fun z => step hL h q z (term n z)

theorem term_diff (n : ℕ) : Differentiable ℂ (term hL h q n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    have hm : Differentiable ℂ (fun z : ℂ => (h:ℂ)⁻¹ • (q - z • (1:Curve L))) :=
      by fun_prop
    have hk := (K hL).differentiable
    exact (hk.comp (ih.snd.const_smul (h:ℂ)⁻¹)).prodMk (hk.comp (hm.mul ih.fst))

def rateBound (R : ℝ) := ‖(h:ℂ)⁻¹‖ * (1+‖q‖+R)

theorem term_estimate (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) (x : Icc (0:ℝ) L) :
    ‖(term hL h q n z).1 x‖ ≤ maj (rateBound h q R) x n ∧
    ‖(term hL h q n z).2 x‖ ≤ maj (rateBound h q R) x n := by
  have hR := (norm_nonneg z).trans hz
  induction n generalizing x with
  | zero => simp [term,maj]
  | succ n ih =>
    simp only [term,step]
    constructor
    · apply K_bound
      intro t
      rw [ContinuousMap.smul_apply,norm_smul]
      exact mul_le_mul (le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg q]))
        (ih t).2 (norm_nonneg _) (by unfold rateBound; positivity)
    · apply K_bound
      intro t
      rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,norm_mul,norm_smul,
        ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
      apply mul_le_mul _ (ih t).1 (norm_nonneg _) (by unfold rateBound; positivity)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [q.norm_coe_le_norm t])

theorem term_bound (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖term hL h q n z‖ ≤ maj (rateBound h q R) L n := by
  have hR := (norm_nonneg z).trans hz
  have hn : 0 ≤ rateBound h q R := by unfold rateBound; positivity
  have hp : 0 ≤ maj (rateBound h q R) L n := by unfold maj; positivity
  have hl (x : Icc (0:ℝ) L) : maj (rateBound h q R) x n ≤ maj (rateBound h q R) L n := by
    have := x.property.1
    unfold maj
    gcongr
    exact x.property.2
  rw [Prod.norm_def,max_le_iff]
  constructor
  · exact (ContinuousMap.norm_le _ hp).mpr fun x => (term_estimate hL h q n z hz x).1.trans (hl x)
  · exact (ContinuousMap.norm_le _ hp).mpr fun x => (term_estimate hL h q n z hz x).2.trans (hl x)

def wave (z : ℂ) := ∑' n, term hL h q n z

theorem wave_diff : Differentiable ℂ (wave hL h q) := by
  intro z
  let R := ‖z‖ + 1
  have hs : Summable (maj (rateBound h q R) L) := Real.summable_pow_div_factorial _
  have ha : DifferentiableOn ℂ (wave hL h q) (Metric.ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hs
      (fun n => (term_diff hL h q n).differentiableOn) Metric.isOpen_ball
      fun n w hw => term_bound hL h q n w (le_of_lt (by simpa [Metric.mem_ball] using hw))
  exact ha.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R,Metric.mem_ball]))

theorem wave_eq (z : ℂ) : wave hL h q z = (0,1) + step hL h q z (wave hL h q z) := by
  have hs : Summable (fun n => term hL h q n z) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial (rateBound h q ‖z‖ * L))
      (fun n => term_bound hL h q n z le_rfl)
  have h₁ := (ContinuousLinearMap.fst ℂ (Curve L) (Curve L)).hasSum hs.hasSum
  have h₂ := (ContinuousLinearMap.snd ℂ (Curve L) (Curve L)).hasSum hs.hasSum
  have hb : HasSum (fun n => term hL h q (n+1) z) (step hL h q z (wave hL h q z)) :=
    ((K hL).hasSum (h₂.const_smul (h:ℂ)⁻¹)).prodMk
      ((K hL).hasSum (h₁.mul_left ((h:ℂ)⁻¹ • (q - z • (1:Curve L)))))
  exact hs.tsum_eq_zero_add.trans (congrArg ((0,1) + ·) hb.tsum_eq)

end BoundaryControl.Proof.Spectrum.Volterra
