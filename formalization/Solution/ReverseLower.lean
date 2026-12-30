module

public import Solution.TailAction

/-! The lower half of the reverse-drift rate formula. It also gives an exponential obstruction at all positive times below the uniform threshold. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K t r s y : ℝ} {f g : ℝ → ℝ}


private theorem merge_actions {C K D u r s t : ℝ}
    (hr : r ≤ s-2*t) (hh : 0 < h)
    (hu : h^2 * u^2 * Real.exp (s/h) ≤ K*C)
    (hv : h^2 * Real.exp (-(2*t)/h) ≤ D^2*u^2) :
    h^4 * Real.exp (r/h) ≤ D^2*K*C := by
  calc
    _ ≤ h^4 * Real.exp ((s-2*t)/h) := by gcongr
    _ = h^2 * Real.exp (s/h) * (h^2 * Real.exp (-(2*t)/h)) := by
      rw [sub_eq_add_neg,add_div,Real.exp_add]
      ring
    _ ≤ h^2 * Real.exp (s/h) * (D^2*u^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = D^2 * (h^2 * u^2 * Real.exp (s/h)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)

theorem reverse_lower (B : Band L a c 0) (ha : Negative L a)
    (ht : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ENNReal.ofReal (Real.exp ((reverseRate L a T-ε)/h)) ≤
      cost L a c h T := by
  have ha' := B.ha.continuousOn
  obtain ⟨E,he,he'⟩ := (reverse_greatest B.hL ha' T).1
  obtain ⟨δ,hd,hd',hb⟩ := trial_action B.hL ha' T he.1 (half_pos hε)
  obtain ⟨K,_,hk⟩ := exists_p_bound ha'
  let C := B.tailFactor δ^2 * B.testFactor (E+1) K
  have hp : reverseRate L a T - ε < reverseRate L a T - ε/2 := by linarith
  filter_upwards [poly_exp_gap hp C 4,edge_level B he hd hd,
    reaction_small B.hc.continuousOn,B.eventually_gap,self_mem_nhdsWithin,
    (eventually_lt_nhds B.gap_pos).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds B.hL).filter_mono nhdsWithin_le_nhds]
    with h hg hlev hc hq (hh : 0 < h) hs h₁ h₂
  obtain ⟨i,hi,x,hx,hx',hφ,hv⟩ := hlev
  let J : Gapped L a c h := ⟨B,hh,hq⟩
  by_contra! hn
  have hu := J.isolated_cost ha hc ht (Real.exp_pos _).le hn.le i
    (hs.le.trans (J.energy i)) h₁.le h₂.le hk
    (show i.energy ≤ E+1 by linarith [(abs_lt.mp hi).2])
  have hw := J.tail_lower hd i hi hx hv hφ
  have hj := hb i.energy x hi (Ioo_subset_Icc_self hx) hx'
  change G L a E - T*E = reverseRate L a T at he'
  rw [he'] at hj
  exact hg.not_ge (merge_actions hj hh hu hw)

theorem reverse_rate (B : Band L a c 0) (ha : Negative L a) (ht : tauReal L a < T) :
    ExponentialRate L a c T (reverseRate L a T) := by
  intro ε hε
  have ht' := (tauReal_pos B.hL B.ha.continuousOn (.inr ha)).trans ht
  exact (reverse_lower B ha ht'.le hε).and (reverse_upper B ha ht hε)

end BoundaryControl.Proof.Spectrum
