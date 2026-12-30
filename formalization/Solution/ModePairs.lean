module

public import Solution.Fixed
public import Mathlib.Algebra.BigOperators.Fin

/-! Finite modal pairs for the original observation norm. The first component is the flux in input time, the second is the adjoint at elapsed time T. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


variable {L T h A : ℝ} {a c φ : ℝ → ℝ}

theorem mode_scale (hm : Mode L a c h A φ) (s : ℝ) :
    Mode L a c h A (fun x => s * φ x) := by
  refine ⟨contDiffOn_const.mul hm.1, by simp [hm.2.1], by simp [hm.2.2.1], ?_⟩
  intro x hx
  rw [deriv_const_mul_field', deriv_const_mul_field]
  calc
    _ = s * (-(h^2) * deriv (deriv φ) x +
          (V a x + h * (c x - deriv a x / 2)) * φ x) := by ring
    _ = _ := by rw [hm.2.2.2 x hx]; ring

/-- Packaging the three finite-list binders of TerminalZero. -/
structure Modes (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) where
  n : ℕ
  E : Fin n → ℝ
  φ : Fin n → ℝ → ℝ
  mode : ∀ j, Mode L a c h (E j) (φ j)

namespace Modes

variable (u v : Modes L a c h)

def state (t : ℝ) : ℝ → ℝ := adjoint a h u.E u.φ t
def out : ℝ → ℝ := flux L h u.E u.φ

def append : Modes L a c h where
  n := u.n + v.n
  E := Fin.append u.E v.E
  φ := Fin.append u.φ v.φ
  mode := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [Fin.append_left] using u.mode i
    · intro i
      simpa only [Fin.append_right] using v.mode i

def scale (s : ℝ) : Modes L a c h where
  n := u.n
  E := u.E
  φ := fun j x => s * u.φ j x
  mode := fun j => mode_scale (u.mode j) s

theorem state_append (t x : ℝ) :
    (u.append v).state t x = u.state t x + v.state t x := by
  simp only [state, append, adjoint]
  erw [Fin.sum_univ_add (a := u.n) (b := v.n)]
  simp only [Fin.append_left, Fin.append_right, mul_add]

theorem out_append (t : ℝ) : (u.append v).out t = u.out t + v.out t := by
  simp only [out, append, flux]
  erw [Fin.sum_univ_add (a := u.n) (b := v.n)]
  simp only [Fin.append_left, Fin.append_right, mul_add]

theorem state_scale (s t x : ℝ) :
    (u.scale s).state t x = s * u.state t x := by
  simp only [state, scale, adjoint, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem out_scale (s t : ℝ) : (u.scale s).out t = s * u.out t := by
  simp only [out, scale, flux, derivWithin_const_mul_field, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem out_cont : Continuous u.out := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact (Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).div_const h)).mul continuous_const

theorem state_cont (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (t : ℝ) :
    ContinuousOn (u.state t) (Icc 0 L) := by
  apply (gauge_smooth hL ha h).continuousOn.mul
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (u.mode j).1.continuousOn

end Modes

def modalPairs (L : ℝ) (a c : ℝ → ℝ) (h T : ℝ) (p : Data T) (q : Data L) : Prop :=
  ∃ u : Modes L a c h, p =ᵐ[dx T] (fun t => u.out (T-t)) ∧ q =ᵐ[dx L] u.state T

theorem modal_linear (L : ℝ) (a c : ℝ → ℝ) (h T : ℝ) : LinearPairs (modalPairs L a c h T) := by
  constructor
  · let u : Modes L a c h := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0⟩
    refine ⟨u, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 (dx T)] with t ht
      refine ht.trans ?_
      simp [u, Modes.out, flux]
    · filter_upwards [Lp.coeFn_zero ℝ 2 (dx L)] with x hx
      refine hx.trans ?_
      simp [u, Modes.state, adjoint]
  · rintro p p' q q' ⟨u, hp, hq⟩ ⟨v, hp', hq'⟩
    refine ⟨u.append v, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add p p', hp, hp'] with t ht h₁ h₂
      rw [ht, Pi.add_apply, h₁, h₂, Modes.out_append]
    · filter_upwards [Lp.coeFn_add q q', hq, hq'] with x hx h₁ h₂
      rw [hx, Pi.add_apply, h₁, h₂, Modes.state_append]
  · rintro r p q ⟨u, hp, hq⟩
    refine ⟨u.scale r, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul r p, hp] with t ht h₁
      rw [ht, Pi.smul_apply, h₁, Modes.out_scale, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul r q, hq] with x hx h₁
      rw [hx, Pi.smul_apply, h₁, Modes.state_scale, smul_eq_mul]

theorem Modes.realize (u : Modes L a c h) (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (T : ℝ) : ∃ p : Data T, ∃ q : Data L, p =ᵐ[dx T] (fun t => u.out (T-t)) ∧
      q =ᵐ[dx L] u.state T := by
  have hp := memLp_dx (L := T)
    (u.out_cont.comp (show Continuous (fun t => T-t) from continuous_const.sub continuous_id)).continuousOn
  have hq := memLp_dx (u.state_cont hL ha T)
  exact ⟨hp.toLp _, hq.toLp _, hp.coeFn_toLp, hq.coeFn_toLp⟩

theorem Modes.norm_out (u : Modes L a c h) {p : Data T}
    (hp : p =ᵐ[dx T] (fun t => u.out (T-t))) :
    ‖p‖^2 = ∫ t, u.out t ^ 2 ∂dx T := by
  rw [norm_square p hp]
  exact reverse_integral T (fun t => u.out t ^ 2)

theorem Modes.pair_out (u : Modes L a c h) {p : Data T}
    (hp : p =ᵐ[dx T] (fun t => u.out (T-t))) (f : Data T) :
    inner ℝ f p = ∫ t, f (T-t) * u.out t ∂dx T := by
  rw [pairing f p hp, ← reverse_integral T (fun t => f t * u.out (T-t))]
  simp only [sub_sub_cancel]

theorem terminal_pair_iff {y₀ : Data L} {f : Data T}
    (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) :
    TerminalZero L a c h T y₀ f ↔
      ∀ p q, modalPairs L a c h T p q → inner ℝ f p + inner ℝ y₀ q = 0 := by
  constructor
  · rintro hz p q ⟨u,hp,hq⟩
    rw [u.pair_out hp, pairing y₀ q hq, add_comm]
    exact hz u.n u.E u.φ u.mode
  · intro he n E φ hm
    let u : Modes L a c h := ⟨n, E, φ, hm⟩
    obtain ⟨p,q,hp,hq⟩ := u.realize hL ha T
    have hh := he p q ⟨u,hp,hq⟩
    rw [u.pair_out hp, pairing y₀ q hq, add_comm] at hh
    exact hh

end BoundaryControl.Proof
