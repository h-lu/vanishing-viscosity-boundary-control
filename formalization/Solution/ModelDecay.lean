module

public import Solution.SpatialSpeed

/-! Uniform exponential domination of the constant-coefficient Dirichlet profile. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Rescale

open Spectrum Turning Short Edge Distribution HalfLine
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {v₁ v₂ q₁ q₂ u₁ u₂ : ℝ → ℝ}


variable (B : Band L a c 0)
include B


theorem model_decay (hd : Gain L a d) (he : m L a/2 ≤ E) (ht : 0 < t) :
    |model L a E t| ≤ B.pref*Real.exp (-d*t) := by
  have hl := right_mem_Icc.mpr B.hL.le
  have hv := v_pos B
  have hk := B.κ_pos
  have hy := (half_pos (low B)).trans_le he
  have hc := hd.2 L hl _ he
  have hs : |V a L+E+(V a L-E)| ≤ 2*(p a L-d)*Real.sqrt (V a L+E)+1*0 := by
    rw [abs_of_pos (show 0 < V a L+E+(V a L-E) by linarith)]
    unfold root at hc
    linarith only [hc]
  have h := (wave_flow t (V a L-E)).transfer ht one_pos (sine_zero _) hk le_rfl
    (k := fun _ => V a L+E) continuousOn_const (fun _ _ => B.klower hy.le _ hl)
    (p := fun _ => p a L-d) continuousOn_const (by
      intro x _
      refine ⟨_,hasDerivAt_const _ _,?_⟩
      have hh := speed_bound one_pos (low B) (le_refl (0:ℝ))
        ((m_le B.ha.continuousOn hl).trans (le_add_of_nonneg_right hy.le)) abs_zero.le hs
      simpa only [zero_div,zero_add] using hh)
      (right_mem_Icc.mpr ht.le)
  simp only [cosine_zero,abs_one,intervalIntegral.integral_const,sub_zero,smul_eq_mul,zero_mul,
    zero_div,Real.exp_zero,div_one,mul_one] at h
  rw [model,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add,show -p a L*t + t*(p a L-d) = -d*t by ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.one_le_exp_iff.mpr (div_nonneg (mul_nonneg B.beta_pos.le B.hL.le) (by norm_num)))
    hk.le) (Real.exp_pos _).le

end BoundaryControl.Proof.Endpoint.Rescale
