module

public import Solution.PositiveEnd
public import Solution.NegativeShort

/-! The subcritical clause of Theorem 1.1 for all signs, all possible zero sets and every strictly positive time below the uniform time. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


open Short

theorem subcritical (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    ∀ T : ℝ, 0 < T → ENNReal.ofReal T < uniformTime L a c →
      ∃ r : ℝ, 0 < r ∧ ExponentialRate L a c T r := by
  intro T hT ht
  rcases (m_nonneg hL ha.continuousOn).eq_or_lt with hz|hm
  · obtain ⟨s,hs,hl⟩ := early_cost hL ha hc hT (by
      rw [tau_top_of_zero hL ha hz.symm,ENNReal.top_div_of_ne_top (by norm_num)]
      exact ENNReal.ofReal_lt_top)
    obtain ⟨y,hy,he,hc'⟩ := last_zero hL ha.continuousOn hz.symm
    obtain ⟨r,hr⟩ : ∃ r, ExponentialRate L a c T r := by
      rcases hc' with hn|⟨hy',hp⟩
      · exact nonpositive_end hL ha hc hy he hn hT
      exact positive_end hL ha hc ⟨hy.1,hy'⟩ he hp hT
    exact ⟨r,rate_positive hr hs (hl.mono fun _ h => h.le),hr⟩
  rcases (drift_sign hL ha.continuousOn).mp hm with hp|hn
  · exact positive_subcritical hL ha hc hp hT ht
  exact negative_subcritical hL ha hc hn hT ht

end BoundaryControl.Proof
