module

public import Solution.DualIntegral
import all Solution.RightLift

/-! The terminal right-hand lift, now tested with the original drift of either sign. -/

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


variable (G : Gapped L a c h)

def rightProbe (x : ℝ) := G.H.y (-1) x / G.H.y (-1) L

theorem rightProbe_cont : ContinuousOn (rightProbe G) (Icc 0 L) :=
  (G.H.flow (-1)).uc.div_const _

theorem rightProbe_norm (H : Shift L a c b f μ) (hf : ∀ t ∈ Icc 0 L, 0 ≤ 1+h*f t)
    (hx : x ∈ Icc 0 L) :
    |rightProbe G x / gauge b h x| ≤ Real.exp (F b L/h) := by
  have h₀ := right_mem_Icc.mpr H.hL.le
  have hu (t : ℝ) (ht : t ∈ Icc 0 L) : 0 ≤ G.H.y (-1) t :=
    (div_nonneg ht.1 G.hh.le).trans (G.y_lower zero_le_one ht)
  have hmon := mono_ratio G.hh G.B.hL (G.H.flow (-1))
    (gauge_flow (show Medium L b f h from ⟨H.hL,H.hb,H.hf,G.hh⟩))
    (fun t ht => by linarith [hf _ ht,H.potential h ht,H.hm])
    (fun _ _ => Real.exp_pos _) hu (G.H.y_zero _) (G.H.vel_zero _)
  have hy := G.y_pos zero_le_one
  have hg : 0 < gauge b h x := Real.exp_pos _
  rw [rightProbe,div_right_comm,abs_of_nonneg (div_nonneg (div_nonneg (hu _ hx) hg.le) hy.le)]
  apply (div_le_div_of_nonneg_right (hmon hx h₀ hx.2) hy.le).trans_eq
  rw [div_right_comm,div_self hy.ne',gauge,one_div,← Real.exp_neg,neg_div,neg_neg]

theorem rightProbe_pair (i : Level L a c h) :
    pair L (rightProbe G) i.φ = -h*i.rightFlux/(i.energy+1) := by
  have hr := real_relation G.H i (-1)
  rw [sub_neg_eq_add] at hr
  have he : pair L (rightProbe G) i.φ = pair L (G.H.y (-1)) i.φ / G.H.y (-1) L := by
    rw [pair,pair,← integral_div]
    simp only [rightProbe,div_mul_eq_mul_div]
  rw [he]
  have hy := G.y_pos zero_le_one
  have hp := G.positive i
  field_simp
  linarith

include G in
theorem rightProbe_test (H : Shift L a c b f μ) (hf : ∀ t ∈ Icc 0 L, 0 ≤ 1+h*f t)
    (hΩ : 0 < Ω) (ht : 0 ≤ T) (hC : 0 ≤ C) (hc : Bounded L a c b h T C)
    (S : Finset (Level L a c h)) :
    functional S (dual S Level.energy Ω h T) T (rightProbe G) ≤
      Real.exp (F b L/h) * (Real.sqrt L * (C*Real.sqrt T)) := by
  obtain ⟨u,g⟩ := groups_realized G.H S (dual S Level.energy Ω h T)
  have ht' := test_integral G.H H.hb hC ht hc g (obs_bound G hΩ ht g) (rightProbe_cont G)
    (Real.exp_pos (F b L/h)).le (K := 0)
  rw [mul_zero,zero_add] at ht'
  exact ht' (fun x hx => by
    rw [abs_mul,zero_add]
    exact mul_le_mul_of_nonneg_right (rightProbe_norm G H hf hx) (abs_nonneg _))

end BoundaryControl.Proof.Short
