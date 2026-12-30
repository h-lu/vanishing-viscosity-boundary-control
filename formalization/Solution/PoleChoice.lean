module

public import Solution.PoleEstimate

/-! A fixed positive pole works for every timing with transit below the target time. -/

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


structure PoleChoice (L : ℝ) (a c : ℝ → ℝ) (T y ε : ℝ) where
  k : ℝ
  r : ℝ
  η : ℝ
  hk : 1 < k
  hr : 0 < r
  hη : 0 < η
  below : r < Band.gap L a 0
  slow : k^2*r ≤ (k-1)*2*m L a
  small : k*r*trace L a 0 < ε
  boost : ∀ Ω, Timing L a c T Ω →
    (r + radius Ω r)*T/2 + k*r*trace y a 0 + 8*η < T*Ω/2 + r*trace L a 0

theorem lower_frequency (B : Band L a c 0) (ht : T < tauReal L a) :
    ∃ v : ℝ, 0 < v ∧ ∀ Ω, Timing L a c T Ω → v < Ω := by
  have he := ((span_cont B) 0 (by exact le_rfl)).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨v,hv,hv'⟩ := ((show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin).and
    (he.eventually_const_lt (ht.trans_eq (span_zero B).symm))).exists
  refine ⟨v,hv,fun Ω J => lt_of_not_ge fun h => ?_⟩
  exact hv'.not_ge ((span_compare B J.hΩ.le h).1.trans J.high.le)

theorem pole_choice (B : Band L a c 0) (ht : T + tauReal y a < tauReal L a) (hε : 0 < ε) :
    Nonempty (PoleChoice L a c T y ε) := by
  obtain ⟨v,hv,hv'⟩ := lower_frequency B (lt_of_le_of_lt
    (le_add_of_nonneg_right (tau_nonneg y a)) ht)
  have h₀ : T/2 + 1*trace y a 0 < trace L a 0 := by
    linarith [trace_zero y a,trace_zero L a]
  have hu : Continuous (fun k : ℝ => T/2 + k*trace y a 0) := by fun_prop
  obtain ⟨k,hk,hk'⟩ := ((show ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k from self_mem_nhdsWithin).and
    (hu.continuousWithinAt.tendsto.eventually_lt_const h₀)).exists
  let θ := (trace L a 0 - (T/2 + k*trace y a 0))/3
  have hp : 0 < θ := by unfold θ; linarith
  have hm : 0 < m L a := by simpa using B.low
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), k^2*r < (k-1)*2*m L a :=
    (continuous_const.mul continuous_id).continuousWithinAt.tendsto.eventually_lt_const
      (by simpa using mul_pos (mul_pos (sub_pos.mpr hk) (by norm_num : (0:ℝ) < 2)) hm)
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), k*r*trace L a 0 < ε :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousWithinAt.tendsto.eventually_lt_const
      (by simpa using hε)
  have h₃ : ∀ᶠ r in 𝓝[>] (0:ℝ), T*r/2 < θ*v :=
    ((continuous_const.mul continuous_id).div_const _).continuousWithinAt.tendsto.eventually_lt_const
      (by simpa using mul_pos hp hv)
  obtain ⟨r,hr,hr',h₁,h₂,h₃⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (((eventually_lt_nhds B.gap_pos).filter_mono nhdsWithin_le_nhds).and
      (h₁.and (h₂.and h₃)))).exists
  refine ⟨⟨k,r,θ*r/8,hk,hr,by positivity,hr',h₁.le,h₂,fun Ω J => ?_⟩⟩
  have hd := pole_duration J.hΩ J.ht hr
    (h₃.le.trans (mul_le_mul_of_nonneg_left (hv' Ω J).le hp.le))
  have hl : T/2 + k*trace y a 0 + 2*θ < trace L a 0 := by unfold θ; linarith
  linarith only [hd,mul_lt_mul_of_pos_left hl hr]

end BoundaryControl.Proof.Short
