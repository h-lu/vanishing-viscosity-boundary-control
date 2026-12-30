module

public import Solution.Negative

/-! Strict increase and continuity of the real logarithmic slope below the minimum of the potential. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


def speed (L : ℝ) (a : ℝ → ℝ) (t : ℝ) := trace L a t + trace L a (-t)
def phase (L : ℝ) (a : ℝ → ℝ) := Dirichlet.prim (speed L a)

theorem speed_zero (L : ℝ) (a : ℝ → ℝ) : speed L a 0 = tauReal L a := by
  rw [speed,neg_zero,← two_mul,trace_zero]

theorem speed_nonneg (L : ℝ) (a : ℝ → ℝ) (t : ℝ) : 0 ≤ speed L a t :=
  add_nonneg (trace_nonneg _ _ _) (trace_nonneg _ _ _)

theorem trace_cont (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hd : D < m L a) : ContinuousOn (trace L a) (Icc (-D) D) := by
  let v := IccExtend hL.le (fun t => V a t)
  have hv : Continuous v := continuous_IccExtend_iff.mpr (cont_V ha).domRestrict
  let f := fun (s : Icc (-D) D) (x : ℝ) => (2*Real.sqrt (v x + s))⁻¹
  have hc : Continuous (Function.uncurry f) := by
    refine (continuous_const.mul ((hv.comp continuous_snd).add
      (continuous_subtype_val.comp continuous_fst)).sqrt).inv₀ ?_
    rintro ⟨s,t⟩
    have hm : m L a ≤ v t := m_le ha (projIcc 0 L hL.le t).property
    exact (mul_pos (by norm_num : (0:ℝ) < 2)
      (Real.sqrt_pos_of_pos (show 0 < v t+s by linarith [s.property.1]))).ne'
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_parametric_integral_of_continuous (μ := volume) hc
    (isCompact_Icc (a := (0:ℝ)) (b := L))).congr ?_
  intro s
  rw [integral_Icc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with t ht
  unfold f
  rw [show v t = V a t from IccExtend_of_mem hL.le _ ht]
  rfl

theorem speed_cont (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : D < m L a) :
    ContinuousOn (speed L a) (Icc 0 D) := by
  have hc := trace_cont hL ha hd
  exact (hc.mono (show Icc 0 D ⊆ Icc (-D) D from fun t ht => ⟨by linarith [ht.1,ht.2],ht.2⟩)).add
    (hc.comp continuousOn_id.neg (fun t ht => ⟨neg_le_neg ht.2,by
      change -t ≤ D
      linarith [ht.1,ht.2]⟩))

private theorem point_strict {v : ℝ} (h₁ : 0 ≤ s) (h₂ : s < t) (h₃ : t < v) :
    (2*Real.sqrt (v+s))⁻¹+(2*Real.sqrt (v+-s))⁻¹ <
      (2*Real.sqrt (v+t))⁻¹+(2*Real.sqrt (v+-t))⁻¹ := by
  let f := fun x => (2*Real.sqrt (v+x))⁻¹+(2*Real.sqrt (v-x))⁻¹
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt f (1/(4*Real.sqrt (v-x)^3)-1/(4*Real.sqrt (v+x)^3)) x := by
    have hp : 0 < v+x := by linarith [hx.1]
    have hm : 0 < v-x := by linarith [hx.2]
    have hp' := Real.sqrt_pos_of_pos hp
    have hm' := Real.sqrt_pos_of_pos hm
    have h := ((((hasDerivAt_id' x).const_add v).sqrt hp.ne').const_mul 2).inv
      (by positivity)
    have h' := ((((hasDerivAt_id' x).const_sub v).sqrt hm.ne').const_mul 2).inv
      (by positivity)
    convert h.add h' using 1
    field_simp
    ring
  have hu : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hd _ (Ioo_subset_Icc_self hx)).deriv,sub_pos]
    have hv : 0 < v-x := by linarith [hx.2]
    exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hv.le (by linarith [hx.1]))
        (Real.sqrt_nonneg _) (by decide)) (by norm_num))
  simpa only [f,sub_eq_add_neg] using hu ⟨h₁,h₂.le⟩
    (right_mem_Icc.mpr (h₁.trans h₂.le)) h₂

theorem speed_lt (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L))
    (hs : 0 ≤ s) (ht : s < t) (hd : t < m L a) : speed L a s < speed L a t := by
  let f := fun r x => rootInv a r x + rootInv a (-r) x
  have hc (r : ℝ) (hr : r ∈ Icc 0 t) := rootInv_cont ha
    (z := r) (by linarith [hr.1,hr.2])
  have hc' (r : ℝ) (hr : r ∈ Icc 0 t) := rootInv_cont ha
    (z := -r) (by linarith [hr.2])
  have he (r : ℝ) (hr : r ∈ Icc 0 t) : speed L a r = ∫ x, f r x ∂dx L :=
    (integral_add (integrable_dx (hc _ hr)) (integrable_dx (hc' _ hr))).symm
  have hi (r : ℝ) (hr : r ∈ Icc 0 t) : ContinuousOn (f r) (Icc 0 L) :=
    (hc _ hr).add (hc' _ hr)
  have hs' : s ∈ Icc 0 t := ⟨hs,ht.le⟩
  have ht' := right_mem_Icc.mpr (hs.trans ht.le)
  have hp (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < f t x - f s x :=
    sub_pos.mpr (point_strict hs ht (hd.trans_le (m_le ha hx)))
  rw [he _ hs',he _ ht',← sub_pos,← integral_sub (integrable_dx (hi _ ht'))
    (integrable_dx (hi _ hs')),integral_dx hL.le]
  exact intervalIntegral.integral_pos hL ((hi _ ht').sub (hi _ hs'))
    (fun _ hx => (hp _ (Ioc_subset_Icc_self hx)).le)
    ⟨0,left_mem_Icc.mpr hL.le,hp _ (left_mem_Icc.mpr hL.le)⟩

end BoundaryControl.Proof.Spectrum.Forward
