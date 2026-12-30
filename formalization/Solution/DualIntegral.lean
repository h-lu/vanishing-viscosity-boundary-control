module

public import Solution.Reweight

/-! A test integral on the physical interval, with separate control for any prefix where a comparison weight is needed. -/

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


variable {ψ : ℝ → ℝ} {A K : ℝ}

theorem abs_cell (hL : 0 < L) {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 L)) :
    (∫ t, |q t| ∂dx L) ≤ Real.sqrt L * Real.sqrt (∫ t, q t^2 ∂dx L) := by
  let y := IccExtend hL.le (fun t => q t)
  have hc : Continuous y := continuous_IccExtend_iff.mpr hq.domRestrict
  have he : y =ᵐ[dx L] q := (ae_Icc L).mono fun t ht => IccExtend_of_mem hL.le _ ht
  have h₁ : (∫ t, |y t| ∂dx L) = ∫ t, |q t| ∂dx L :=
    integral_congr_ae (he.mono fun _ h => congrArg abs h)
  have h₂ : (∫ t, y t^2 ∂dx L) = ∫ t, q t^2 ∂dx L :=
    integral_congr_ae (he.mono fun _ h => congrArg (·^2) h)
  rw [← h₁,← h₂]
  exact abs_average hL.le hc

theorem obs_bound (G : Gapped L a c h) (hΩ : 0 < Ω) (ht : 0 ≤ T)
    (g : Groups u₁ S (dual S Level.energy Ω h T)) :
    (∫ t, u₁.out t^2 ∂dx T) ≤ T := by
  have he : ∀ t ∈ Icc 0 T, |u₁.out t| ≤ 1 := by
    rw [g.signal_eq]
    exact fun t hx => dual_le _ G.positive (energy_injective _ _ _ _) hΩ G.hh hx
  simpa using square_cell_upper ht u₁.out_cont.continuousOn he

def functional (S : Finset (Level L a c h)) (w : Level L a c h → ℝ) (T : ℝ)
    (ψ : ℝ → ℝ) :=
  ∑ i ∈ S, w i / i.flux * Real.exp (-i.energy*T/h) * pair L ψ i.φ

theorem functional_eq (H : Medium L a c h) (g : Groups u₁ S w)
    (hψ : ContinuousOn ψ (Icc 0 L)) (b : ℝ → ℝ) (T : ℝ) :
    functional S w T ψ = ∫ x, ψ x/gauge b h x * reweight b u₁ T x ∂dx L := by
  let f := fun i : Level L a c h => w i / i.flux * Real.exp (-i.energy*T/h)
  change (∑ i ∈ S, f i * pair L ψ i.φ) = _
  rw [← pair_series S f hψ]
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with x hx
  rw [reweight_sum H g b T hx,series,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg : gauge b h x ≠ 0 := Real.exp_ne_zero _
  unfold f
  field_simp

theorem test_integral (H : Medium L a c h) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hC : 0 ≤ C) (ht : 0 ≤ T) (hc : Bounded L a c b h T C) (g : Groups u₁ S w)
    (ho : (∫ t, u₁.out t^2 ∂dx T) ≤ T)
    (hψ : ContinuousOn ψ (Icc 0 L)) (hA : 0 ≤ A)
    (hy : ∀ x ∈ Icc 0 L, |ψ x/gauge b h x * reweight b u₁ T x| ≤
      K + A * |reweight b u₁ T x|) :
    functional S w T ψ ≤ L*K + A*(Real.sqrt L * (C*Real.sqrt T)) := by
  have hr := reweight_cont H hb u₁ T
  have hk := (hψ.div (gauge_smooth H.hL hb h).continuousOn (fun _ _ => Real.exp_ne_zero _)).mul hr
  have hz : Real.sqrt (∫ x, reweight b u₁ T x ^ 2 ∂dx L) ≤ C*Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt ht]
    exact ⟨by positivity,(hc u₁).trans (mul_le_mul_of_nonneg_left ho (sq_nonneg C))⟩
  rw [functional_eq H g hψ b]
  apply (le_abs_self _).trans
  apply abs_integral_le_integral_abs.trans
  have hi := (integrable_dx hr.abs).const_mul A
  apply (integral_mono_ae (integrable_dx hk.abs) ((integrable_const K).add hi)
    ((ae_Icc L).mono hy)).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const K) hi,integral_const_mul,int_const_dx H.hL.le]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((abs_cell H.hL hr).trans
    (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg L))) hA)

end BoundaryControl.Proof.Short
