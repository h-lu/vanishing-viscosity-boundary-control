module

public import Solution.ConstantFlow

/-! Stability of the rescaled real flow on a fixed finite interval under a uniform perturbation of the coefficient. -/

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


theorem energy_algebra (hM : 0 ≤ M) (hq : |x| ≤ M) (hd : |y| ≤ δ) (u v : ℝ) :
    2*u*v + 2*v*(x*u+y) ≤ (M+2)*(u^2+v^2+δ^2) := by
  have h₁ : 2*x*u*v ≤ M*(u^2+v^2) := by
    refine (le_abs_self _).trans ?_
    simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg (abs_nonneg u) (abs_nonneg v)),
      mul_le_mul_of_nonneg_left (show 2*|u| * |v| ≤ u^2+v^2 by
        linarith only [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]) hM]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h₂
  linarith only [h₁,h₂,sq_nonneg (v-y),sq_nonneg (u-v),sq_nonneg δ,sq_nonneg u,
    mul_nonneg hM (sq_nonneg δ)]

theorem difference (hL : 0 < L) (U : Flow L 1 q₁ u₁ v₁) (V : Flow L 1 q₂ u₂ v₂)
    (hu : u₁ 0 = u₂ 0) (hv : v₁ 0 = v₂ 0)
    (hm : 0 ≤ M) (hq : ∀ x ∈ Icc 0 L, |q₁ x| ≤ M)
    (he : ∀ x ∈ Icc 0 L, |(q₁ x-q₂ x)*u₂ x| ≤ δ) :
    (u₁ L-u₂ L)^2 ≤ δ^2*Real.exp (L*(M+2)) := by
  let e x := (u₁ x-u₂ x)^2+(v₁ x-v₂ x)^2+δ^2
  have hc : ContinuousOn e (Icc 0 L) :=
    (((U.uc.sub V.uc).pow 2).add ((U.vc.sub V.vc).pow 2)).add continuousOn_const
  have hd (t) (ht : t ∈ Ioo 0 L) : ∃ r, HasDerivAt e r t ∧ r ≤ (M+2)*e t := by
    refine ⟨_,((((U.du _ ht).sub (V.du _ ht)).pow 2).add
      (((U.dv _ ht).sub (V.dv _ ht)).pow 2)).add_const _,?_⟩
    have hi := Ioo_subset_Icc_self ht
    simp only [div_one,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,e]
    linarith only [energy_algebra hm (hq _ hi) (he _ hi) (u₁ t-u₂ t) (v₁ t-v₂ t)]
  have ht := integral_gronwall hL hc (b := fun _ => M+2) continuousOn_const hd
    (right_mem_Icc.mpr hL.le)
  have h₀ : e 0 = δ^2 := by simp [e,hu,hv]
  rw [h₀,Dirichlet.prim,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at ht
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans ht)

end BoundaryControl.Proof.Endpoint.Rescale
