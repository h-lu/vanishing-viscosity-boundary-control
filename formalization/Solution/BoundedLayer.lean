module

public import Solution.LinearTurning

/-! Local compact bounds for the normalized layer and its derivatives. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


theorem local_energy (h : x ≤ y) (hu : ContinuousOn u (Icc x y))
    (hv : ContinuousOn v (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt u (v t) t ∧ HasDerivAt v (q t*u t) t ∧ |q t| ≤ M) :
    Ratio ((1+M)*y-(1+M)*x) (u x^2+v x^2) (u y^2+v y^2) := by
  have H := growth_ratio h ((hu.pow 2).add (hv.pow 2))
    (v := fun _ => 0) continuousOn_const (w := fun t => (1+M)*t)
    (continuousOn_const.mul continuousOn_id) (by
      intro t ht
      obtain ⟨h₁,h₂,h₃⟩ := hd _ ht
      refine ⟨_,_,_,(h₁.pow 2).add (h₂.pow 2),hasDerivAt_const _ _,
        (hasDerivAt_id' t).const_mul (1+M),?_⟩
      simp only [Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,
        mul_zero,sub_zero]
      rw [show 2*u t*v t+2*v t*(q t*u t) = (1+q t)*(2*u t*v t) by ring,abs_mul]
      refine mul_le_mul (by simpa using (abs_add_le 1 (q t)).trans (add_le_add le_rfl h₃)) ?_ (abs_nonneg _) (by linarith [abs_nonneg (q t)])
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (u t+v t),sq_nonneg (u t-v t)])
  simpa using! H

theorem Layer.initial_bound (a : Layer M) (hr : M ≤ R) (hs : (M^2)^2/R ≤ 1/2)
    (hl : R ≤ a.l) :
    a.u (-R)^2+a.v (-R)^2 ≤
      (Real.exp (tailError M R))^2+(Real.exp (tailError M R)*Real.sqrt (Real.sqrt (M*R)))^2 := by
  have hp := a.mp.trans_le hr
  have ht : -R ∈ Icc (-a.l) 0 := ⟨neg_le_neg hl,neg_nonpos.mpr hp.le⟩
  have hq := a.left (Icc_subset_Icc_right a.rp.le ht) (neg_neg_of_pos hp)
  have hl' := a.low _ (Icc_subset_Icc_right a.rp.le ht)
  have hu' := a.local_q (Icc_subset_Icc_right a.rp.le ht)
  rw [abs_neg,abs_of_pos hp,abs_of_pos hq] at hl' hu'
  have hj : 1 ≤ Real.sqrt (Real.sqrt (a.q (-R))) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (le_of_mul_le_mul_left
      ((mul_one M).trans_le (hr.trans hl')) a.mp))
  have hk := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hq)
  have hi := (a.incoming (a.one.trans hr) hs hl).right
  have hz : 0 ≤ a.area R := intervalIntegral.integral_nonneg ht.2 (fun _ _ => Real.sqrt_nonneg _)
  have hh := hi.trans (mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)))
  unfold Layer.amp grow position velocity at hh
  have h₁ := a.up _ ht
  have h₂ := a.vp _ ht
  apply add_le_add
  · apply pow_le_pow_left₀ h₁ _ 2
    linarith only [hh,mul_le_mul_of_nonneg_right hj h₁,div_nonneg h₂ hk.le]
  apply pow_le_pow_left₀ h₂ _ 2
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hu'))
    (Real.exp_pos _).le)
  apply (div_le_iff₀ hk).mp
  exact (le_add_of_nonneg_left (mul_nonneg hk.le h₁)).trans hh

theorem bounded_local (M R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in layers M, ∀ t ∈ Icc (-R) R, |a.u t| ≤ B ∧ |a.v t| ≤ B := by
  obtain ⟨N,⟨hn,hs⟩,hn',hn''⟩ := ((tail_zone M).and
    ((eventually_ge_atTop M).and (eventually_ge_atTop R))).exists
  let K := Real.exp (tailError M N)
  let A := K^2+(K*Real.sqrt (Real.sqrt (M*N)))^2
  let C := A * Real.exp ((1+M*N)*N-(1+M*N)*(-N))
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  filter_upwards [layers_long M N] with a ha t ht
  have ht' := Icc_subset_Icc (neg_le_neg hn'') hn'' ht
  have hx := neg_le_neg ha.1
  have hy := ht'.2.trans ha.2
  have hi := Icc_subset_Icc hx hy
  have he := local_energy ht'.1 (q := a.q) (M := M*N) (a.uc.mono hi) (a.vc.mono hi) (by
    intro x h
    have h' := Ioo_subset_Ioo hx hy h
    exact ⟨a.du _ h',a.dv _ h',(a.local_q (Ioo_subset_Icc_self h')).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h.1.le,h.2.le.trans ht'.2⟩) a.mp.le)⟩)
  have hb : a.u t^2 + a.v t^2 ≤ C := by
    have hm := a.mp
    have hn₀ := zero_lt_one.trans_le hn
    exact he.right.trans (mul_le_mul (a.initial_bound hn' hs ha.1)
      (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left ht'.2 (by positivity)) le_rfl))
      (Real.exp_pos _).le (by unfold A; positivity))
  exact ⟨Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (a.v t)]),
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (a.u t)])⟩

end BoundaryControl.Proof.Turning
