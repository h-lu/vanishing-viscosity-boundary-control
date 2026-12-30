module

public import Solution.SlowBand

/-! The determinant ODE in the length scale h obeys the quantitative forbidden transfer lemma. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Amplitude

open Spectrum Turning Short Edge Distribution
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}


theorem scale_mem (hh : 0 < h) (ht : t ∈ Icc 0 (L/h)) : h*t ∈ Icc 0 L :=
  ⟨mul_nonneg hh.le ht.1,(le_div_iff₀' hh).mp ht.2⟩

theorem scale_in (hh : 0 < h) (ht : t ∈ Ioo 0 (L/h)) : h*t ∈ Ioo 0 L :=
  ⟨mul_pos hh ht.1,(lt_div_iff₀' hh).mp ht.2⟩

theorem scale_cont (hh : 0 < h) (hc : ContinuousOn f (Icc 0 L)) :
    ContinuousOn (fun t => f (h*t)) (Icc 0 (L/h)) :=
  hc.comp (continuousOn_const.mul continuousOn_id) (fun _ ht => scale_mem hh ht)

namespace Slow

variable (H : Slow M L h q g) (U : Flow L h q u w)

include H


include U in
theorem segment :
    Segment 0 (L/h) 1 (fun t => q (h*t)) (fun t => h*g (h*t))
      (fun t => u (h*t)) (fun t => w (h*t)) := by
  refine ⟨(div_pos H.hl H.hh).le,scale_cont H.hh H.qc,
    continuousOn_const.mul (scale_cont H.hh H.gc),scale_cont H.hh U.uc,scale_cont H.hh U.vc,
    fun t ht => H.pos _ (scale_mem H.hh ht),?_,?_,?_⟩
  · intro t ht
    have he := (H.dq _ (scale_in H.hh ht)).comp t ((hasDerivAt_id' t).const_mul h)
    simpa only [mul_one,mul_comm,Function.comp_apply] using! he
  · intro t ht
    have he := (U.du _ (scale_in H.hh ht)).comp t ((hasDerivAt_id' t).const_mul h)
    simpa only [mul_one,div_mul_cancel₀ _ H.hh.ne',Function.comp_apply] using! he
  intro t ht
  have he := (U.dv _ (scale_in H.hh ht)).comp t ((hasDerivAt_id' t).const_mul h)
  simpa only [one_mul,mul_one,div_mul_cancel₀ _ H.hh.ne',Function.comp_apply] using! he

theorem control :
    Control 0 (L/h) (M^2*h) (fun t => q (h*t)) (fun t => h*g (h*t))
      (fun t => 16*M^3*h^2*t) := by
  have hh := H.hh
  have hb (t) (ht : t ∈ Icc 0 L) : |h*g t| ≤ M*h*q t := by
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (H.bound _ ht) hh.le).trans_eq (by ring)
  refine ⟨by positivity,H.small,by fun_prop,?_,?_⟩
  · intro t ht
    have hi := scale_mem hh ht
    exact (correction_bound H.one (H.pos _ hi) (H.inv _ hi) hh.le (hb _ hi)
      (show |(0:ℝ)| ≤ M*h^2*q (h*t) by
        have := H.pos _ hi
        have := zero_lt_one.trans_le H.one
        rw [abs_zero]; positivity)).1
  intro t ht
  have hi := scale_in hh ht
  have hj := Ioo_subset_Icc_self hi
  obtain ⟨d,hd,hb'⟩ := H.dg _ hi
  have ha := (hd.comp t ((hasDerivAt_id' t).const_mul h)).const_mul h
  have he : |h*(d*(h*1))| ≤ M*h^2*q (h*t) := by
    rw [abs_mul,abs_mul,abs_of_pos hh,mul_one,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' hh.le)
      hh.le).trans_eq (by ring)
  refine ⟨_,_,ha,(hasDerivAt_id' t).const_mul _,?_⟩
  linarith only [(correction_bound H.one (H.pos _ hj) (H.inv _ hj) hh.le (hb _ hj) he).2]

end Slow

end BoundaryControl.Proof.Endpoint.Amplitude
