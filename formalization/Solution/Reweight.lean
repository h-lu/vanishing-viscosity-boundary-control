module

public import Solution.CompareDrift

/-! Matching arbitrary finite packets in both directions under an additive spectral shift. -/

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


def reweight (b : ℝ → ℝ) (u : Modes L a c h) (T x : ℝ) :=
  adjoint b h u.E u.φ T x

def Bounded (L : ℝ) (a c b : ℝ → ℝ) (h T C : ℝ) : Prop :=
  ∀ u : Modes L a c h, (∫ x, reweight b u T x ^ 2 ∂dx L) ≤ C^2 * (∫ t, u.out t ^ 2 ∂dx T)

theorem reweight_eq (b : ℝ → ℝ) (u : Modes L a c h) (T x : ℝ) :
    reweight b u T x = Real.exp ((F a x-F b x)/h)*u.state T x := by
  unfold reweight Modes.state adjoint
  rw [← mul_assoc,← Real.exp_add,show (F a x-F b x)/h+-F a x/h = -F b x/h by ring]

theorem reweight_cont (H : Medium L a c h) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (u : Modes L a c h) (T : ℝ) : ContinuousOn (reweight b u T) (Icc 0 L) := by
  simp_rw [funext (reweight_eq b u T)]
  exact (((F_smooth H.hL H.ha).sub (F_smooth H.hL hb)).div_const h).exp.continuousOn.mul
    (u.state_cont H.hL H.ha _)

theorem reweight_sum (H : Medium L a c h) (g : Groups u₁ S w) (b : ℝ → ℝ)
    (T : ℝ) (hx : x ∈ Icc 0 L) :
    reweight b u₁ T x = ∑ i ∈ S, w i / i.flux * Real.exp (-i.energy*T/h) *
      (gauge b h x * i.φ x) := by
  rw [reweight_eq,g.state_real H hx,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Real.exp ((F a x-F b x)/h)*gauge a h x = gauge b h x := by
    rw [gauge,gauge,← Real.exp_add,show (F a x-F b x)/h+-F a x/h = -F b x/h by ring]
  rw [← he]
  ring

def adapt (u : Modes L b f h) (μ : ℝ)
    (hq : ∀ x ∈ Icc 0 L, Q L a c h x = Q L b f h x + μ) : Modes L a c h where
  n := u.n
  E := fun j => u.E j + μ
  φ := u.φ
  mode := by
    intro j
    obtain ⟨hd,hl,hr,he⟩ := u.mode j
    refine ⟨hd,hl,hr,fun x hx => ?_⟩
    have hh := hq x (Ioo_subset_Icc_self hx)
    simp only [Q,W,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hh
    rw [hh]
    linarith [he x hx]

section Adapt
variable (u : Modes L b f h) (μ : ℝ)
  (hq : ∀ x ∈ Icc 0 L, Q L a c h x = Q L b f h x + μ)

private theorem translate (e t : ℝ) :
    Real.exp (-(e+μ)*t/h) = Real.exp (-μ*t/h) * Real.exp (-e*t/h) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem adapt_out (t : ℝ) :
    (adapt u μ hq).out t = Real.exp (-μ*t/h)*u.out t := by
  simp only [Modes.out,flux,adapt,translate,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem adapt_state (d : ℝ → ℝ) (t x : ℝ) :
    reweight d (adapt u μ hq) t x = Real.exp (-μ*t/h)*reweight d u t x := by
  simp only [reweight,adjoint,adapt,translate,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem adapt_energy (hM : ∀ t ∈ Icc 0 T, Real.exp (-μ*t/h) ≤ M) :
    (∫ t, (adapt u μ hq).out t ^ 2 ∂dx T) ≤ M^2 * (∫ t, u.out t ^ 2 ∂dx T) := by
  rw [← integral_const_mul]
  apply integral_mono_ae ((adapt u μ hq).out_energy T) ((u.out_energy T).const_mul _)
  filter_upwards [ae_Icc T] with t ht
  rw [adapt_out,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (hM _ ht) 2) (sq_nonneg _)

end Adapt

namespace Shift
variable (H : Shift L a c b f μ)
include H

theorem upper (hh : 0 < h) (hC : 0 ≤ C) (hb : Bounded L a c b h T C) :
    cost L b f h T ≤ ENNReal.ofReal (Real.exp (μ*T/h)*C) := by
  rw [cost_le_iff H.hL H.hb (mul_nonneg (Real.exp_pos _).le hC)]
  intro u
  let v := adapt u μ (fun _ hx => H.potential h hx)
  have ho : (∫ t, v.out t ^ 2 ∂dx T) ≤ ∫ t, u.out t ^ 2 ∂dx T := by
    rw [← one_mul (∫ t, u.out t ^ 2 ∂dx T),← one_pow 2]
    apply adapt_energy
    intro t ht
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.hm) ht.1) hh.le
  have hs := hb v
  simp only [v,adapt_state,mul_pow,integral_const_mul] at hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Real.exp_pos (-μ*T/h)))
  apply hs.trans
  rw [mul_pow,← mul_assoc,← mul_assoc,← mul_pow,← Real.exp_add,neg_mul,neg_div,
    neg_add_cancel,Real.exp_zero,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_left ho (sq_nonneg _)

theorem lower (hh : 0 < h) (hC : 0 ≤ C) (hb : cost L b f h T ≤ ENNReal.ofReal C) :
    Bounded L a c b h T C := by
  have hq (x) (hx : x ∈ Icc 0 L) : Q L b f h x = Q L a c h x + -μ := by
    rw [H.potential h hx]; ring
  intro u
  let v := adapt u (-μ) hq
  have ho : (∫ t, v.out t ^ 2 ∂dx T) ≤ Real.exp (-(-μ)*T/h)^2 * (∫ t, u.out t ^ 2 ∂dx T) := by
    apply adapt_energy
    intro t ht
    rw [Real.exp_le_exp,neg_neg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 H.hm) hh.le
  have hs : (∫ x, reweight b v T x ^ 2 ∂dx L) ≤ C^2 * (∫ t, v.out t ^ 2 ∂dx T) :=
    (cost_le_iff H.hL H.hb hC).mp hb v
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Real.exp_pos (-(-μ)*T/h)))
  have he : (∫ x, reweight b v T x ^ 2 ∂dx L) =
      Real.exp (-(-μ)*T/h)^2 * (∫ x, reweight b u T x ^ 2 ∂dx L) := by
    simp_rw [v,adapt_state,mul_pow,integral_const_mul]
  rw [← he,mul_left_comm]
  exact hs.trans (mul_le_mul_of_nonneg_left ho (sq_nonneg _))

end Shift

end BoundaryControl.Proof.Short
