module

public import Solution.ReverseTerm

/-! Upper half of the reverse-drift rate law at times strictly above the transit threshold. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K : ℝ}
open HalfLine
variable {u : Modes L a c h} {b : Level L a c h → ℝ}


namespace Band

variable (B : Band L a c 0)

def traceBudget := (1+B.C)*trace L a 0
def reverseFactor (δ M K : ℝ) := B.termFactor δ M K * B.traceBudget

theorem traceBudget_nonneg : 0 ≤ B.traceBudget :=
  mul_nonneg (add_pos zero_lt_one B.cpos).le (trace_nonneg _ _ _)

theorem reverseFactor_nonneg (hd : 0 < δ) (hm : 0 ≤ M) (K : ℝ) :
    0 ≤ B.reverseFactor δ M K :=
  mul_nonneg (B.termFactor_pos hd hm K).le B.traceBudget_nonneg

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


theorem trace_budget (hh : h ≤ 1) (S : Finset (Level L a c h)) :
    (∑ i ∈ S, h/i.energy) ≤ G.B.traceBudget := by
  have hs := G.weight_bound S (R := 0) le_rfl
  simp only [weight,add_zero] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_of_le_one_left G.B.cpos.le hh)) (trace_nonneg _ _ _))

theorem reverse_state (ha : Negative L a) (g : Groups u S b) (hh : h ≤ 1)
    (hl : ∀ i : Level L a c h, h ≤ i.energy)
    (hd : 0 < δ) (hs : h*G.B.N ≤ δ) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ K) (ht : tauReal L a ≤ T-δ)
    (hx : x ∈ Icc 0 L) :
    |u.state T x| ≤ G.B.reverseFactor δ M K * Real.exp (reverseSurplus L a T δ/h) *
      ‖packet S Level.energy h b‖ := by
  rw [g.state_real G.H hx T]
  apply (Finset.abs_sum_le_sum_abs _ S).trans
  apply (Finset.sum_le_sum (fun i hi => G.term_decay ha hi hh (hl i) hd hs hm hb hr ht hx b)).trans
  have hp := G.B.termFactor_pos hd hm K
  rw [← Finset.mul_sum,Band.reverseFactor]
  exact (mul_le_mul_of_nonneg_left (G.trace_budget hh S) (by positivity)).trans_eq (by ring)

theorem reverse_cost {d γ : ℝ} (ha : Negative L a) (mh : Margin L a c h T d γ)
    (hl : lateFactor h d γ ≤ 1) (hh : h ≤ 1)
    (hd : 0 < δ) (hs : h*G.B.N ≤ δ) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ K) (ht : tauReal L a ≤ T-δ) :
    cost L a c h T ≤ ENNReal.ofReal
      (Real.sqrt (2*L) * G.B.reverseFactor δ M K * Real.exp (reverseSurplus L a T δ/h)) := by
  have hp := G.B.reverseFactor_nonneg hd hm K
  have hy := G.B.hL
  rw [cost_le_iff G.B.hL G.B.ha (by positivity)]
  intro u
  obtain ⟨S,b,g⟩ := groups_exist G.B.hL u
  have hv : ∀ i : Level L a c h, h ≤ i.energy := fun i => mh.scale.trans (mh.high i).le
  apply (square_cell_upper hy.le (u.state_cont hy G.B.ha T) (fun _ hx =>
    G.reverse_state ha g hh hv hd hs hm hb hr ht hx)).trans
  rw [mul_pow,mul_pow (Real.sqrt _ * _),mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  have hg := mul_le_mul_of_nonneg_left (mh.absorb G.B g hl)
    (show 0 ≤ L * (G.B.reverseFactor δ M K * Real.exp (reverseSurplus L a T δ/h))^2
      by positivity)
  linarith only [hg]

end Gapped

theorem reverse_upper (B : Band L a c 0) (ha : Negative L a)
    (ht : tauReal L a < T) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), cost L a c h T ≤ ENNReal.ofReal
      (Real.exp ((reverseRate L a T+ε)/h)) := by
  obtain ⟨δ,hd,ht',hε⟩ := reverseSurplus_small L a ht he
  obtain ⟨M,hm,hb⟩ := Q_deriv_bound B
  obtain ⟨K,_,hr⟩ := exists_p_bound B.ha.continuousOn
  obtain ⟨d,γ,hd',hγ,hma⟩ := margin_exists B ht
  have hl := (lateFactor_zero hd' hγ).eventually_le_const zero_lt_one
  have hg := exp_gap hε zero_lt_one (Real.sqrt (2*L) * B.reverseFactor δ M K)
  filter_upwards [hg,hma,hl,B.eventually_gap,
    (eventually_lt_nhds (div_pos hd B.npos)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with h he' mh hl' hq hs hh
  let G : Gapped L a c h := ⟨B,mh.hh,hq⟩
  apply (G.reverse_cost ha mh hl' hh.le hd ((lt_div_iff₀ B.npos).mp hs).le
    hm.le (hb h mh.hh hh.le) hr ht').trans
  rw [one_mul] at he'
  exact ENNReal.ofReal_le_ofReal he'.le

end BoundaryControl.Proof.Spectrum
