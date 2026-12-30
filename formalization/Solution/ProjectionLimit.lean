module

public import Solution.ProjectedPacket

/-! At critical scale the residual product tends to zero at every fixed positive test frequency. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}

variable {f : ℂ → ℂ} {modes : Modes L a c h}


namespace Scaling
variable (D : Scaling L a c)


theorem product_le (H : Gapped L a c h) (hs : 0 < s) (ht : s*D.vertex h < Band.gap L a 0)
    (S : Finset (Level L a c h)) :
    0 ≤ product S (D.rate h) s ∧ product S (D.rate h) s ≤
      Real.exp ((-s*weight S 0)*(D.width h)⁻¹) := by
  have hv := D.vp H.hh
  have he (i : Level L a c h) := log_bounds hv hs D.B.gap_pos (H.energy i) ht
  have h₁ : 0 < product S (D.rate h) s := Finset.prod_pos fun i _ => (he i).1
  refine ⟨h₁.le,?_⟩
  rw [← Real.log_le_iff_le_exp h₁,product,Real.log_prod
    (f := fun i => factor (D.rate h i) s) (fun i _ => (he i).1.ne'),
    weight,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (he i).2.2.trans ?_
  have hm := D.B.gap_pos
  have hp := H.positive i
  have hu : -2*s*Band.gap L a 0/(Band.gap L a 0+s*D.vertex h) ≤ -s := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht.le hs.le]
  apply (mul_le_mul_of_nonneg_right hu (div_pos hv hp).le).trans_eq
  rw [add_zero]
  have := D.wp H.hh
  have he := D.wh H.hh
  field_simp
  linear_combination -1*he

theorem product_zero (hs : 0 < s) :
    Tendsto (fun p => product p.set (D.rate p.h) s) (stages L a c) (𝓝 0) := by
  have ht : 0 < trace L a 0 := by
    have h₁ := tauReal_pos D.B.hL D.B.ha.continuousOn
      ((drift_sign D.B.hL D.B.ha.continuousOn).mp D.B.m_pos)
    linarith only [trace_zero L a,h₁]
  have hw : Tendsto D.width (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨D.wz,Eventually.mono self_mem_nhdsWithin fun _ h => D.wp h⟩
  have ha := Real.tendsto_exp_atBot.comp (((weight_limit D.B (r := 0) le_rfl).const_mul (-s)).neg_mul_atTop
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) ht) (hw.inv_tendsto_nhdsGT_zero.comp stage_h))
  have hu := (stage_h (L := L) (a := a) (c := c)).eventually ((D.vz.const_mul s).eventually_lt_const
    (by simpa using D.B.gap_pos))
  have hb := ((staged D.B).and hu).mono fun p h => D.product_le h.1.some hs h.2 p.set
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem project_limit (hg : g ∈ tests) :
    Tendsto (fun p => D.project p g) (stages L a c) (𝓝 g) := by
  obtain ⟨n,v,b,hv,he⟩ := tests_rep hg
  have hr := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
    ((D.product_zero (hv i)).smul_const (kernel (v i))).const_smul (b i)
  simp only [zero_smul,smul_zero,Finset.sum_const_zero] at hr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := hr.norm
  rw [norm_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((staged D.B).mono
    fun p h => D.projection_error h.some p.set hv he) ht

end Scaling

end BoundaryControl.Proof.Critical
