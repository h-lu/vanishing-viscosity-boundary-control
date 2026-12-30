module

public import Solution.TurningWronskian

/-! Positivity and uniqueness of the limiting action, without specifying a connection constant. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


theorem zero_propagates (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-t*u t) t) (hx : u x = 0) (hy : v x = 0) (y : ℝ) :
    u y = 0 ∧ v y = 0 := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hd : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have h (a b : ℝ) (hab : a ≤ b) := local_energy (M := |a|+|b|) (q := fun t => -t)
    hab hc.continuousOn hd.continuousOn (fun t ht => ⟨hu t,hv t,by
      rw [abs_neg,abs_le]
      constructor <;> linarith [ht.1,ht.2,abs_nonneg a,abs_nonneg b,neg_le_abs a,le_abs_self b]⟩)
  have hn : u y^2+v y^2 ≤ 0 := by
    rcases le_total x y with hxy|hxy
    · simpa [hx,hy] using (h _ _ hxy).right
    simpa [hx,hy] using (h _ _ hxy).left
  exact ⟨eq_zero_of_pow_eq_zero (le_antisymm (by linarith [sq_nonneg (v y)]) (sq_nonneg _)),
    eq_zero_of_pow_eq_zero (le_antisymm (by linarith [sq_nonneg (u y)]) (sq_nonneg _))⟩

namespace Profile

variable (P Q : Profile M)


theorem nonzero (x : ℝ) : P.u x ≠ 0 ∨ P.v x ≠ 0 := by
  by_contra! h
  obtain ⟨R,hr,hs⟩ := (tail_zone M).exists
  obtain ⟨hu,hv⟩ := zero_propagates P.du P.dv h.1 h.2 (-R)
  have he := (P.incoming R hr hs).left
  simp only [grow,position,velocity,hu,hv,mul_zero,zero_div,add_zero,zero_mul] at he
  exact (Real.exp_pos _).not_ge he

theorem proportional : ∃ c : ℝ, ∀ t : ℝ, P.u t = c*Q.u t ∧ P.v t = c*Q.v t := by
  have hh := P.wr_zero Q
  rw [wr,sub_eq_zero] at hh
  have he : ∃ c : ℝ, P.u 0 = c*Q.u 0 ∧ P.v 0 = c*Q.v 0 := by
    rcases Q.nonzero 0 with h|h
    · exact ⟨P.u 0/Q.u 0,(div_mul_cancel₀ _ h).symm,by
        rw [div_mul_eq_mul_div,eq_div_iff h]; exact hh.symm⟩
    exact ⟨P.v 0/Q.v 0,by rw [div_mul_eq_mul_div,eq_div_iff h]; exact hh,
      (div_mul_cancel₀ _ h).symm⟩
  obtain ⟨c,h₁,h₂⟩ := he
  refine ⟨c,fun t => ?_⟩
  have hz := zero_propagates (u := fun t => P.u t-c*Q.u t) (v := fun t => P.v t-c*Q.v t)
    (fun t => (P.du t).sub ((Q.du t).const_mul c)) (fun t => by
      convert (P.dv t).sub ((Q.dv t).const_mul c) using 1
      ring) (sub_eq_zero.mpr h₁) (sub_eq_zero.mpr h₂) t
  exact ⟨sub_eq_zero.mp hz.1,sub_eq_zero.mp hz.2⟩

theorem unique (x : ℝ) : P.u x = Q.u x ∧ P.v x = Q.v x := by
  obtain ⟨c,hc⟩ := P.proportional Q
  have ht := Q.scaled_gain.const_mul c
  rw [mul_one] at ht
  have h : c = 1 := tendsto_nhds_unique ht (P.scaled_gain.congr' (Eventually.of_forall (by
    intro t
    unfold gain grow position velocity
    rw [(hc _).1,(hc _).2]
    ring)))
  simpa only [h,one_mul] using hc x

theorem out_pos : 0 < P.out := by
  obtain ⟨R,hr,hs⟩ := (tail_zone M).exists
  have hR := zero_lt_one.trans_le hr
  have h : 0 < action R (P.u R) (P.v R) := by
    unfold action
    apply div_pos _ (Real.sqrt_pos_of_pos hR)
    rcases P.nonzero R with h|h
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hR (sq_pos_of_ne_zero h))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (mul_nonneg hR.le (sq_nonneg _))
  exact pos_of_mul_pos_left (h.trans_le (P.outgoing R hr hs).left) (Real.exp_pos _).le

theorem out_eq : P.out = Q.out := by
  have hp : Tendsto (fun R => action R (P.u R) (P.v R)) atTop (𝓝 P.out) :=
    Ratio.squeeze (a := fun _ => P.out) ((tail_zone M).mono fun R h =>
      (P.outgoing _ h.1 h.2).symm) (tail_small M) tendsto_const_nhds
  refine tendsto_nhds_unique hp (Ratio.squeeze (a := fun _ => Q.out) ?_
    (tail_small M) tendsto_const_nhds)
  filter_upwards [tail_zone M] with R h
  rw [(P.unique Q R).1,(P.unique Q R).2]
  exact (Q.outgoing _ h.1 h.2).symm

end Profile

theorem connection (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ Tendsto Layer.output (layers M) (𝓝 K) := by
  by_cases h : NeBot (layers M)
  · obtain ⟨P,_⟩ := profile_ultra _ (Ultrafilter.of_le (layers M))
    refine ⟨P.out,P.out_pos,(tendsto_iff_ultrafilter _ _ _).mpr (fun l hl => ?_)⟩
    obtain ⟨Q,hQ⟩ := profile_ultra l hl
    rwa [P.out_eq Q]
  have hz : layers M = ⊥ := not_neBot.mp h
  exact ⟨1,zero_lt_one,by rw [hz]; exact tendsto_bot⟩

end BoundaryControl.Proof.Turning
