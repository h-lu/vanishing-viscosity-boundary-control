module

public import Solution.RightPoint

/-! Exact exponential rates from arbitrarily narrow two-sided enclosures of the extended cost. -/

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


def Enclosed (L : ℝ) (b f : ℝ → ℝ) (T r ε : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal (Real.exp ((r-ε)/h)) ≤ cost L b f h T ∧
    cost L b f h T ≤ ENNReal.ofReal (Real.exp ((r+ε)/h))

theorem rate_exists (he : ∀ ε : ℝ, 0 < ε → ∃ r, Enclosed L b f T r ε) :
    ∃ r, ExponentialRate L b f T r := by
  obtain ⟨r,hr⟩ := he 1 one_pos
  have hn : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < cost L b f h T ∧ cost L b f h T < ⊤ :=
    hr.mono fun _ hv => ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hv.1,
      hv.2.trans_lt ENNReal.ofReal_lt_top⟩
  simp_rw [rate_iff_log,exists_and_left]
  refine ⟨hn,converge_close (fun ε hε => ?_)⟩
  obtain ⟨s,hs⟩ := he ε hε
  refine ⟨s,?_⟩
  filter_upwards [hn,hs,self_mem_nhdsWithin] with h hu hb (hh : 0 < h)
  have hp := ENNReal.toReal_pos hu.1.ne' hu.2.ne
  rw [ENNReal.ofReal_le_iff_le_toReal hu.2.ne,
      ENNReal.le_ofReal_iff_toReal_le hu.2.ne (Real.exp_pos _).le,
      ← Real.le_log_iff_exp_le hp, ← Real.log_le_iff_le_exp hp,
      div_le_iff₀' hh, le_div_iff₀' hh] at hb
  rw [abs_le]
  constructor <;> linarith

theorem rate_positive (he : ExponentialRate L b f T r) (hs : 0 < s)
    (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal (Real.exp (s/h)) ≤ cost L b f h T) :
    0 < r := by
  obtain ⟨h,hh,hl,he⟩ := ((show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
    (hl.and (he _ (half_pos hs)))).exists
  have hu := hl.trans he.2
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,Real.exp_le_exp,
    div_le_div_iff_of_pos_right hh] at hu
  linarith

theorem rate_of_points (H : Shift L a c b f μ) (hr : r+μ*T < s)
    (hu : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 L, ∃ t : ℝ,
      pointBound L a c h T x (Real.exp (t/h)) ∧ t-F b x ≤ r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), cost L b f h T ≤ ENNReal.ofReal (Real.exp (s/h)) := by
  filter_upwards [hu,self_mem_nhdsWithin,exp_gap hr zero_lt_one (Real.sqrt L)]
    with h hu (hh : 0 < h) hg
  have hp : Bounded L a c b h T (Real.sqrt L * Real.exp (r/h)) := by
    apply point_cost ⟨H.hL,H.ha,H.hc,hh⟩ H.hb
    intro x hx
    obtain ⟨t,ht,hxt⟩ := hu x hx
    refine ⟨_,ht,?_⟩
    rw [gauge,← Real.exp_add,← add_div,Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  apply (H.upper hh (by positivity) hp).trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm,← Real.exp_add,← add_div,add_comm (μ*T),
    show Real.exp (s/h) = 1*Real.exp (s/h) by ring]
  exact hg.le

end BoundaryControl.Proof.Short
