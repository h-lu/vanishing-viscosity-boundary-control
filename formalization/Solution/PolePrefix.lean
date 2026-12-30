module

public import Solution.PoleLower

/-! Splitting the test integral at the start of the final nonnegative segment. -/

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

variable {y : ℝ}

variable {k η θ U : ℝ}


theorem trace_segment (B : Band L a c 0) : MonotoneOn (fun x => trace x a 0) (Icc 0 L) := by
  intro x hx y hy hxy
  change trace x a 0 ≤ trace y a 0
  rw [← sub_nonneg,trace,trace,cell_diff (rootInv_cont B.ha.continuousOn B.low) hx ⟨hxy,hy.2⟩]
  apply intervalIntegral.integral_nonneg hxy
  intro t _
  unfold rootInv root
  positivity

namespace PoleChoice
variable (D : PoleChoice L a c T y ε)

variable (G : Gapped L a c h) (U : PoleLift L a c h D.r D.k)
include G

theorem prefix_bound (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L)
    (hl : loss L a c T Ω < D.η) (hx : x ∈ Icc 0 L) (hs : x ≤ y)
    (hp : pointBound L a c h T x
      (Real.exp ((baseGain L a c T Ω + 2*loss L a c T Ω + D.η + P x a)/h)))
    (ho : (∫ t, u₁.out t^2 ∂dx T) ≤ T) :
    |U.ψ x/gauge b h x * reweight b u₁ T x| ≤
      Real.sqrt T * Real.exp ((D.scale Ω + 3*D.η)/h) := by
  have hg : gauge b h x ≠ 0 := Real.exp_ne_zero _
  rw [show reweight b u₁ T x = gauge b h x * bare u₁ T x by
    simp only [reweight,adjoint,gauge,bare,neg_div],
    ← mul_assoc,div_mul_cancel₀ _ hg,abs_mul]
  apply (mul_le_mul (U.bound _ hx) ((hp u₁).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ho) (Real.exp_pos _).le)) (abs_nonneg _) (Real.exp_pos _).le).trans
  rw [gauge,slower_primitive H.ha.continuousOn H.pos hx,← mul_assoc,← Real.exp_add,
    ← add_div,mul_comm (Real.sqrt T)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg T)
  rw [Real.exp_le_exp,div_le_div_iff_of_pos_right G.hh,scale]
  linarith only [hl,mul_le_mul_of_nonneg_left (trace_segment G.B hx hy hs)
    (mul_pos (zero_lt_one.trans D.hk) D.hr).le]

theorem suffix_bound (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L)
    (hx : x ∈ Icc 0 L) (hs : y ≤ x) :
    |U.ψ x/gauge b h x| ≤ Real.exp ((D.k*D.r*trace L a 0 - offset a b y)/h) := by
  have hg : 0 < gauge b h x := Real.exp_pos _
  rw [abs_div,abs_of_pos hg]
  apply (div_le_div_of_nonneg_right (U.bound _ hx) hg.le).trans
  rw [gauge,gauge,slower_primitive H.ha.continuousOn H.pos hx,← Real.exp_sub,← sub_div,
    Real.exp_le_exp,div_le_div_iff_of_pos_right G.hh]
  have hm := H.offset_mono hy hx hs
  unfold offset at hm ⊢
  linarith only [hm,mul_le_mul_of_nonneg_left (trace_segment G.B hx
    (right_mem_Icc.mpr H.hL.le) hx.2) (mul_pos (zero_lt_one.trans D.hk) D.hr).le]

end PoleChoice

end BoundaryControl.Proof.Short
