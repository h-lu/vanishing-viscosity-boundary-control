module

public import Solution.PacketData

/-! Observation and final-state estimates for a single finite packet, with all constants independent of viscosity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Parabolic

variable {L T h t x : ℝ} {a b : ℝ → ℝ}

namespace Bounds

variable (B : Bounds L T a b)

theorem flux_le (hh : 0 < h) (ht : t ∈ Icc 0 T) :
    h * (B.wave h ((L+1)^2) B.M B.H t 0 * (B.D/h)) ≤
    ((L+1)^2 * B.D * Real.exp (B.M*T)) * Real.exp (-B.ζ/h) := by
  have hl : B.δ^2 ≤ (0-B.γ t)^2 := by
    rw [zero_sub,neg_sq]
    exact pow_le_pow_left₀ B.pos.le (B.left _ ht) _
  have he : B.ζ ≤ B.r B.H t * (0-B.γ t)^2 :=
    mul_le_mul (B.r_ge ht.2) hl (sq_nonneg _) (B.r_pos _ _).le
  rw [mul_assoc (_*B.D),← Real.exp_add]
  calc
    _ = ((L+1)^2 * B.D) * Real.exp (B.M*t - B.r B.H t * (0-B.γ t)^2 / h) := by
      unfold wave
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by
        rw [neg_div,← sub_eq_add_neg]
        exact sub_le_sub (mul_le_mul_of_nonneg_left ht.2 B.m_pos.le)
          (div_le_div_of_nonneg_right he hh.le))) (mul_nonneg (sq_nonneg _) B.d_pos.le)

theorem compare_packet {c : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (eq : b = lower L a c) (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ u : Modes L a c h,
      (∀ x ∈ Icc 0 L, B.under h T x ≤ u.state T x) ∧
      (∀ t ∈ Icc 0 T, |u.out t| ≤
        ((L+1)^2 * B.D * Real.exp (B.M*T)) * Real.exp (-B.ζ/h)) := by
  subst b
  obtain ⟨u,hu⟩ := B.data ha hc hh hh'
  obtain ⟨hp,hs,hn⟩ := state_signs (T := T) u B.hL ha hh
  have hz (t : ℝ) := state_bdry u t
  have hub := B.upper_super hh
  have hup := compare hh (fun _ hx => B.big hx) hp hub
    (fun x hx => (le_abs_self _).trans (hu x hx).2)
    (fun t _ => (hz t).1.trans_le (B.upper_left h t).ge)
    (fun t _ => (hz t).2.trans_le (B.upper_nonneg hh t B.hL.le))
  have hneg := compare hh (fun _ hx => B.big hx) hn hub
    (fun x hx => (neg_le_abs _).trans (hu x hx).2)
    (fun t _ => by simp [B.upper_left,(hz t).1])
    (fun t _ => by simpa [(hz t).2] using B.upper_nonneg hh t B.hL.le)
  refine ⟨u,compare hh (fun _ hx => B.big hx) (B.under_sub hh) hs
    (fun x hx => (hu x hx).1)
    (fun t ht => (B.under_bdry hh ht).1.trans_eq (hz t).1.symm)
    (fun t ht => (B.under_bdry hh ht).2.trans_eq (hz t).2.symm)
    T B.at_end,fun t ht => ?_⟩
  obtain ⟨d,hd,hd'⟩ := state_trace u B.hL ha t
  rw [hd',abs_mul,abs_of_pos hh]
  apply le_trans _ (B.flux_le hh ht)
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply abs_le'.mpr
  exact ⟨trace_le B.hL ((hz t).1.trans (B.upper_left h t).symm) (hup t ht) hd
    (B.upper_trace _ _).hasDerivWithinAt,trace_le B.hL (by simp [(hz t).1,B.upper_left])
      (hneg t ht) hd.neg (B.upper_trace _ _).hasDerivWithinAt⟩

def window := Ioo (B.γ T - B.η) (B.γ T + B.η)

theorem window_sub : B.window ⊆ Ioo 0 L := by
  apply Ioo_subset_Ioo
  · linarith [B.left T B.at_end,B.η_le,B.pos]
  · linarith [B.right T B.at_end,B.η_le,B.pos]

theorem under_le (hh : 0 < h) (hx : x ∈ B.window) :
    B.α * Real.exp (-B.M*T) * Real.exp (-B.ρ/h) -
      ((B.α+L) * Real.exp (B.M*T)) * Real.exp (-B.cut/h) ≤ B.under h T x := by
  have hx' : (x-B.γ T)^2 ≤ B.η^2 :=
    sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
  simp only [under,wave,err,Pi.sub_apply,r,neg_zero,zero_mul,Real.exp_zero,mul_one]
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add,neg_div,neg_div,
    ← sub_eq_add_neg,← sub_eq_add_neg]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx' B.k_pos.le) hh.le) _)) B.α_pos.le) _

end Bounds
end BoundaryControl.Proof.Parabolic
