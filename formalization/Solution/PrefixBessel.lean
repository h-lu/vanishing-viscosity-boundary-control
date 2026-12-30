module

public import Solution.PrefixEnergy

/-! Bessel inequality for a smooth Dirichlet function extended by zero, using only a restricted integration by parts. -/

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


theorem form_le (G : Gapped L a c h) (hx : x ∈ Ioc 0 L) (hf : Smooth L f) (hg : Smooth x g) :
    2 * form x a c h f g ≤ form L a c h f f + form x a c h g g := by
  have H := restrict G.H hx
  have hfx := hf.mono (Icc_subset_Icc le_rfl hx.2)
  apply le_trans _ (add_le_add_left (energy_le G hx hf) _)
  rw [form,form,form,← integral_const_mul,← integral_add
    (integrable_dx (form_cont H hfx hfx)) (integrable_dx (form_cont H hg hg))]
  apply integral_mono_ae ((integrable_dx (form_cont H hfx hg)).const_mul _)
    ((integrable_dx (form_cont H hfx hfx)).add (integrable_dx (form_cont H hg hg)))
  filter_upwards [ae_Icc x] with t ht
  have hq : 0 < Q x a c h t := by
    rw [pot G.H hx ht]
    simpa using G.B.gap_pos.trans_le (G.bound t ⟨ht.1,ht.2.trans hx.2⟩)
  simp only [Pi.add_apply]
  linarith only [mul_nonneg (sq_nonneg h) (sq_nonneg (D x f t-D x g t)),
    mul_nonneg hq.le (sq_nonneg (f t-g t))]

theorem eigen_pair (H : Medium L a c h) (hx : x ∈ Ioc 0 L)
    (i : Level L a c h) (hg : Smooth x g) (hl : g 0 = 0) (hr : g x = 0) :
    form x a c h i.φ g = i.energy * pair x i.φ g := by
  have Hx := restrict H hx
  have hf := i.smooth.mono (Icc_subset_Icc le_rfl hx.2)
  let F := fun y => h^2 * (D x i.φ y * g y)
  let J := fun y => h^2 * (D x i.φ y * D x g y) + Q x a c h y * (i.φ y * g y) -
    i.energy * (i.φ y * g y)
  have hc : ContinuousOn F (Icc 0 x) :=
    continuousOn_const.mul ((D_cont hx.1 hf).mul hg.continuousOn)
  have he : ContinuousOn (fun y => i.energy * (i.φ y * g y)) (Icc 0 x) :=
    continuousOn_const.mul (hf.continuousOn.mul hg.continuousOn)
  have hj : ContinuousOn J (Icc 0 x) := (form_cont Hx hf hg).sub he
  have hd (y) (hy : y ∈ Ioo 0 x) : HasDerivAt F (J y) y := by
    convert ((DD_at hf hy).mul (D_at hg hy)).const_mul (h^2) using 1
    unfold J
    rw [pot H hx (Ioo_subset_Icc_self hy)]
    linear_combination g y * mode_ode i.mode (show y ∈ Ioo 0 L from ⟨hy.1,hy.2.trans_le hx.2⟩)
  apply sub_eq_zero.mp
  rw [form,pair,← integral_const_mul,← integral_sub
    (integrable_dx (form_cont Hx hf hg)) (integrable_dx he)]
  exact (primitive hx.1 hc hj hd).trans (by simp [F,hl,hr])

theorem coord (H : Medium L a c h) (hx : x ∈ Ioc 0 L)
    (S : Finset (Level L a c h)) (hg : Smooth x g) (hl : g 0 = 0) (hr : g x = 0) :
    form x a c h (series S (fun i => pair x i.φ g)) g =
      ∑ i ∈ S, i.energy * (pair x i.φ g)^2 := by
  let d := fun i : Level L a c h => pair x i.φ g
  let f := fun i : Level L a c h => fun t =>
    d i * (h^2 * (D x i.φ t * D x g t) + Q x a c h t * (i.φ t * g t))
  have hf (i : Level L a c h) (_ : i ∈ S) : Integrable (f i) (dx x) :=
    (integrable_dx (form_cont (restrict H hx)
      (i.smooth.mono (Icc_subset_Icc le_rfl hx.2)) hg)).const_mul _
  have he : form x a c h (series S d) g = ∫ y, ∑ i ∈ S, f i y ∂dx x := by
    apply integral_congr_ae
    filter_upwards [ae_Icc x] with t ht
    rw [deriv hx (series_smooth S d) ht,series_D _ _ H.hL ⟨ht.1,ht.2.trans hx.2⟩,series]
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold f; rw [deriv hx i.smooth ht]; ring
  change form x a c h (series S d) g = _
  rw [he,integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_const_mul]
  change d i * form x a c h i.φ g = _
  rw [eigen_pair H hx i hg hl hr]
  unfold d
  ring

theorem bessel (G : Gapped L a c h) (hx : x ∈ Ioc 0 L)
    (S : Finset (Level L a c h)) (hg : Smooth x g) (hl : g 0 = 0) (hr : g x = 0) :
    ∑ i ∈ S, i.energy * (pair x i.φ g)^2 ≤ form x a c h g g := by
  have hu := form_le G hx (series_smooth S (fun i => pair x i.φ g)) hg
  rw [series_energy _ _ G.H,coord G.H hx S hg hl hr] at hu
  linarith

end Prefix

end BoundaryControl.Proof.Short
