module

public import Solution.SlitDamping

/-! Uniform kernel control on the sector and decay on each closing wall. -/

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

variable {σ K : ℝ} {z : ℂ}
open Contour

variable {d σ γ X τ : ℝ} {ζ : ℂ}
open Bend


def KernelBound (Ω d T σ K : ℝ) :=
  ∀ {L h : ℝ} {a c : ℝ → ℝ} {S : Finset (Level L a c h)}
    (A : SetUp S T Ω σ) (x : ℝ) {z ζ : ℂ}, h ≤ 1 → z.re = 0 → d ≤ ζ.re → |ζ.im| ≤ ζ.re →
    ‖slitKernel A x z ζ‖ ≤ K * Real.exp (-ζ.re*(σ*Ω/(2*h))) * ‖A.G.H.Y (energy Ω ζ) x‖

theorem kernel_bound (hΩ : 0 < Ω) (hd : 1 < d) (ht : σ < T) :
    ∃ K : ℝ, 0 < K ∧ KernelBound Ω d T σ K := by
  obtain ⟨r,hr,hh⟩ := energy_cone hΩ hd
  refine ⟨kernelFactor Ω (T-σ) r,kernelFactor_pos hΩ (sub_pos.mpr ht) hr,?_⟩
  intro L h a c S A x z ζ hh' hz hζ hi
  have hu : ζ ∈ domain := hd.trans_le hζ
  have he := hh ζ hζ
  have hv := smooth_damping hr (sub_pos.mpr ht) (show 0 < 2*Ω by positivity)
    ((zero_lt_one.trans hd).trans_le hζ) he.1 he.2 (energy_norm hΩ hu hi) A.G.hh hh'
  have h₁ : ‖A.A.U (height Ω ζ)‖⁻¹ ≤ 2 := by
    have hk := kernel_U A hu
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have h₂ : ‖energy Ω ζ-z‖⁻¹ ≤ r⁻¹ := by
    apply inv_anti₀ hr
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,hz,sub_zero]
    exact he.2
  have h₃ := mul_le_mul (mul_le_mul (mul_le_mul (height_div hΩ hu) hv
    (by positivity) hΩ.le) h₁ (by positivity) (by positivity)) h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃
    (Real.exp_pos (-ζ.re*(σ*Ω/(2*h)))).le) (norm_nonneg (A.G.H.Y (energy Ω ζ) x))
  rw [slitKernel,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,
    damp_norm (σ*Ω/(2*h)),div_eq_mul_inv,mul_inv,mul_inv,← inv_pow]
  apply le_trans _ h₄
  exact le_of_eq (by ring)

variable (A : SetUp S T Ω σ)

theorem decays (hb : KernelBound Ω d T σ K) (hK : 0 < K) (hd : 1 < d) (hσ : 0 < σ)
    (hh : h ≤ 1) (hx : x ∈ Icc 0 L) (hz : z.re = 0) :
    Decay d (slitKernel A x z) := by
  have hΩ := A.hΩ
  have hh' := A.G.hh
  let τ := σ*Ω/(2*h)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨C,hC⟩ := A.G.H.growth (show 0 < τ/(4*Ω) by positivity)
  refine ⟨slit_diff A x hz,K*Real.exp C,τ/2,by positivity,by positivity,fun ζ hζ hi => ?_⟩
  apply (hb A x hh hz hζ hi).trans
  apply (mul_le_mul_of_nonneg_left (hC _ _ hx) (by positivity)).trans
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le
  have hv := mul_le_mul_of_nonneg_left (energy_norm hΩ (hd.trans_le hζ) hi)
    (by positivity : 0 ≤ τ/(4*Ω))
  rw [show τ/(4*Ω)*(2*Ω*ζ.re) = τ/2*ζ.re by field_simp; ring] at hv
  change -ζ.re*τ+(C+τ/(4*Ω)*‖energy Ω ζ‖) ≤ _
  linarith

end BoundaryControl.Proof.Short
