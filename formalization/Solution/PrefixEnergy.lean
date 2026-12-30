module

public import Solution.Prefix

/-! The energy of a full-interval function dominates its restricted energy. The mass of a zero extension is exact. -/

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

variable {f g : ℝ → ℝ} {x y : ℝ} {z : ℂ}
variable {U : Finset (Level x a c h)}

namespace Prefix


theorem extended_cont (hx : x ∈ Ioc 0 L) (hf : ContinuousOn f (Icc 0 x)) :
    ContinuousOn (fun y => f (min y x)) (Icc 0 L) :=
  hf.comp (continuous_id.min continuous_const).continuousOn
    (fun _ hy => ⟨le_min hy.1 hx.1.le,min_le_right _ _⟩)

theorem extend_pair (hx : x ∈ Ioc 0 L) (hf : ContinuousOn f (Icc 0 x)) (hr : f x = 0)
    (hg : ContinuousOn g (Icc 0 L)) :
    pair L g (fun y => f (min y x)) = pair x g f := by
  have hc : ContinuousOn (fun y => g y*f (min y x)) (Icc 0 L) := hg.mul (extended_cont hx hf)
  have h₁ := ContinuousOn.intervalIntegrable_of_Icc hx.1.le
    (hc.mono (Icc_subset_Icc (le_refl 0) hx.2)) (μ := volume)
  have h₂ := ContinuousOn.intervalIntegrable_of_Icc hx.2
    (hc.mono (Icc_subset_Icc hx.1.le le_rfl)) (μ := volume)
  have hz : (∫ y in x..L, g y*f (min y x)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := L) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro y hy
    simp only [min_eq_right hy.1,hr,mul_zero]
  rw [pair,pair,integral_dx (hx.1.le.trans hx.2),integral_dx hx.1.le,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,hz,add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1.le]
  exact fun y hy => by simp only [min_eq_left hy.2]

theorem parseval (H : Medium L a c h) (hx : x ∈ Ioc 0 L) (hf : ContinuousOn f (Icc 0 x))
    (hr : f x = 0) :
    HasSum (fun i : Level L a c h => (pair x i.φ f)^2) (pair x f f) := by
  have ht := H.parseval (extended_cont hx hf)
  have he : pair x (fun y => f (min y x)) f = pair x f f :=
    integral_congr_ae ((ae_Icc x).mono fun y hy => by simp only [min_eq_left hy.2])
  rw [extend_pair hx hf hr (extended_cont hx hf),he] at ht
  exact ht.congr_fun (fun i => by rw [extend_pair hx hf hr i.cont])

theorem energy_le (G : Gapped L a c h) (hx : x ∈ Ioc 0 L) (hf : Smooth L f) :
    form x a c h f f ≤ form L a c h f f := by
  have h₁ : form x a c h f f =
      ∫ t in (0:ℝ)..x, h^2*(D L f t * D L f t)+Q L a c h t*(f t*f t) := by
    rw [form,integral_dx hx.1.le]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1.le]
    intro y hy
    simp only [deriv hx hf hy,pot G.H hx hy]
  rw [h₁,form,integral_dx G.B.hL.le]
  apply intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2 _
    ((form_cont G.H hf hf).intervalIntegrable_of_Icc G.B.hL.le)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hv : 0 < Q L a c h t := by
    simpa using G.B.gap_pos.trans_le (G.bound t (Ioc_subset_Icc_self ht))
  simp only [Pi.zero_apply]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
    (mul_nonneg hv.le (mul_self_nonneg _))

end Prefix

end BoundaryControl.Proof.Short
