module

public import Solution.Margin

/-! Bounds for the late observation and for the positive-drift state, both measured in the original real half-line norm. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

open Contour HalfLine

variable {L h T x t d γ : ℝ} {a c : ℝ → ℝ}
variable {u : Modes L a c h} {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

variable {y : ℝ} {z : ℂ}


def lateFactor (h d γ : ℝ) := costFactor γ * Real.exp (-γ*d/h)

theorem lateFactor_pos (hγ : 0 < γ) : 0 < lateFactor h d γ :=
  mul_pos (costFactor_pos hγ) (Real.exp_pos _)

namespace Margin

variable (M : Margin L a c h T d γ)
include M

theorem estimate (S : Finset (Level L a c h)) (b : Level L a c h → ℝ)
    {f : ℂ → ℂ} (hf : Decays f) {A α : ℝ} (ha : 0 < α) (hA : 0 < A)
    (hb : ∀ {y z}, Ray d y z → α * ‖f z‖ ≤
      A * Real.exp ((-(d+y)*T + y*correction L a y)/h)) :
    α * ‖∑ i ∈ S, (b i:ℂ)*f i.energy‖ ≤ lateFactor h d γ * A * ‖packet S Level.energy h b‖ := by
  let C := (A/α)*Real.exp (-γ*d/h)*‖packet S Level.energy h b‖
  have hc : 0 ≤ C := by unfold C; positivity
  have he {y : ℝ} {z : ℂ} (r : Ray d y z) :
      h * ‖f z * cauchy S Level.energy b z‖ ≤ C * Real.exp (-γ*y/h) := by
    have hu : ‖f z‖ ≤ A/α * Real.exp ((-(d+y)*T + y*correction L a y)/h) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ α]
      exact hb r
    rw [norm_mul,mul_left_comm]
    apply (mul_le_mul hu (M.cauchy_le S b r) (mul_nonneg M.hh.le (norm_nonneg _))
      (by positivity)).trans_eq
    unfold C
    rw [show ((d+y)*(T-γ) - y*correction L a y)/h =
        -γ*d/h + (-γ*y/h) - ((-(d+y)*T + y*correction L a y)/h) by ring,
      Real.exp_sub,Real.exp_add]
    field_simp
  apply (mul_le_mul_of_nonneg_left
    (wing_estimate hf M.hd (fun i _ => M.high i) M.hh M.hγ hc he) ha.le).trans_eq
  unfold C lateFactor
  field_simp

theorem out_bound (B : Band L a c 0) (G : Groups u S b) (ht : T ≤ t) :
    |u.out t| ≤ lateFactor h d γ * ‖packet S Level.energy h b‖ * Real.exp (-(t-T)) := by
  have hp := M.hT.trans_le ht
  have hd := M.hd
  have hh := M.hh
  have hb {y : ℝ} {z : ℂ} (r : Ray d y z) :
      1 * ‖damp (t/h) z‖ ≤ Real.exp (-(t-T)) * Real.exp ((-(d+y)*T+y*correction L a y)/h) := by
    rw [one_mul,damp_norm,r.re,← Real.exp_add,Real.exp_le_exp,← mul_div_assoc]
    field_simp
    have hc := correction_nonneg B.hL B.ha.continuousOn B.m_pos r.hy
    nlinarith [M.scale,r.hy,mul_nonneg r.hy hc,
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr M.scale)]
  have hle := M.estimate S b (damp_decays (div_pos hp hh)) one_pos (Real.exp_pos _) hb
  rw [one_mul,← G.out_eq,Complex.norm_real,Real.norm_eq_abs] at hle
  exact hle.trans_eq (by ring)

theorem state_bound (B : Band L a c 0) (ha : Positive L a) (G : Groups u S b)
    (hx : x ∈ Icc 0 L) :
    |u.state T x| ≤ lateFactor h d γ * B.pref * ‖packet S Level.energy h b‖ := by
  let H := B.medium M.hh
  have hf := damp_growth (div_pos M.hT M.hh) (H.Y_entire x)
    (fun _ hε => by
      obtain ⟨C,hC⟩ := H.growth hε
      exact ⟨C,fun z => hC _ x hx⟩)
  rw [← Real.norm_eq_abs,← Complex.norm_real,G.state_eq H T hx,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine M.estimate S b hf (Real.exp_pos _) B.pref_pos ?_
  intro y z r
  rw [norm_mul,damp_norm,r.re,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (B.Y_simple ha M.hh r M.hd' hx) (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add,← mul_div_assoc,← add_div]
 
end Margin

end BoundaryControl.Proof.Spectrum
