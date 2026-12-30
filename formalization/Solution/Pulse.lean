module

public import Solution.Reflection
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A test supported between two times. Weighted polynomial approximation gives finite exponential probes before and after a translation. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine

variable {T b r s ε : ℝ}

def tent (T b y : ℝ) := max 0 (y - Real.exp (-b)) * max 0 (Real.exp (-T) - y)
def pulse (T b t : ℝ) := Real.exp (-t) * tent T b (Real.exp (-t))

theorem tent_cont (T b : ℝ) : Continuous (tent T b) :=
  (continuous_const.sup (continuous_id.sub continuous_const)).mul
    (continuous_const.sup (continuous_const.sub continuous_id))

theorem pulse_nonneg (T b t : ℝ) : 0 ≤ pulse T b t :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (le_max_left _ _) (le_max_left _ _))

theorem pulse_pos {t : ℝ} (ht : t ∈ Ioo T b) : 0 < pulse T b t :=
  mul_pos (Real.exp_pos _) (mul_pos
    (lt_max_of_lt_right (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg ht.2))))
    (lt_max_of_lt_right (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg ht.1)))))

theorem pulse_left {t : ℝ} (ht : t ≤ T) : pulse T b t = 0 := by
  have he := Real.exp_le_exp.mpr (neg_le_neg ht)
  simp [pulse,tent,max_eq_left (sub_nonpos.mpr he)]

theorem pulse_right {t : ℝ} (ht : b ≤ t) : pulse T b t = 0 := by
  have he := Real.exp_le_exp.mpr (neg_le_neg ht)
  simp [pulse,tent,max_eq_left (sub_nonpos.mpr he)]

theorem pulse_mem (T b : ℝ) : MemLp (pulse T b) 2 measure := by
  have he : Continuous fun t : ℝ => Real.exp (-t) := Real.continuous_exp.comp continuous_id.neg
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((tent_cont T b).continuousOn (s := Icc 0 1))
  refine (exp_mem zero_lt_one).of_le_mul (c := K)
    (he.mul ((tent_cont T b).comp he)).aestronglyMeasurable ?_
  filter_upwards [show ∀ᵐ t ∂measure, 0 < t from ae_restrict_mem measurableSet_Ioi] with t ht
  rw [pulse,norm_mul,mul_comm,neg_one_mul]
  exact mul_le_mul_of_nonneg_right (hK _ ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr ht.le)⟩) (norm_nonneg _)

def test (T b : ℝ) : Space := (pulse_mem T b).toLp _

theorem test_ae (T b : ℝ) : test T b =ᵐ[measure] pulse T b := (pulse_mem _ _).coeFn_toLp

theorem test_short (b : ℝ) (f : Data T) : inner ℝ (short f) (test T b) = 0 := by
  rw [short_inner f (test_ae T b)]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_Icc T] with t ht
  rw [pulse_left ht.2,mul_zero,Pi.zero_apply]

theorem test_future (hT : 0 < T) (hr : 0 < r) (hb : T < b) :
    0 < inner ℝ (future T hr) (test T b) := by
  rw [future_inner hT.le hr (test_ae T b)]
  have hi := ((exp_mem hr).integrable_mul (pulse_mem T b)).mono_measure
    (show volume.restrict (Ioi T) ≤ measure from
      Measure.restrict_mono (Ioi_subset_Ioi hT.le) le_rfl)
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (pulse_nonneg _ _ t)) hi]
  apply lt_of_lt_of_le _ (measure_mono (show Ioo T b ⊆
    Function.support (fun t => Real.exp (-r*t) * pulse T b t)
    from fun _ ht => (mul_pos (Real.exp_pos _) (pulse_pos ht)).ne'))
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self,
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)

def vector (p : Polynomial ℝ) (b : ℝ) : Space :=
  ∑ i ∈ Finset.range (p.natDegree+1),
    p.coeff i • (Real.exp (-((i:ℝ)+1)*b) • kernel ((i:ℝ)+1))

theorem vector_ae (p : Polynomial ℝ) (b : ℝ) :
    vector p b =ᵐ[measure] fun t => Real.exp (-(b+t)) * p.eval (Real.exp (-(b+t))) := by
  let v := fun i : ℕ => p.coeff i • (Real.exp (-((i:ℝ)+1)*b) • kernel ((i:ℝ)+1))
  have hv (i : ℕ) : v i =ᵐ[measure] fun t =>
      p.coeff i * (Real.exp (-((i:ℝ)+1)*b) * Real.exp (-((i:ℝ)+1)*t)) := by
    let s := (i:ℝ)+1
    let d := Real.exp (-s*b)
    filter_upwards [Lp.coeFn_smul (p.coeff i) (d • kernel s), Lp.coeFn_smul d (kernel s),
      kernel_ae (show 0 < s by unfold s; positivity)] with t h₁ h₂ h₃
    change (p.coeff i • d • kernel s : Space) t = _
    rw [h₁,Pi.smul_apply,h₂,Pi.smul_apply,h₃]
    rfl
  let A := Finset.range (p.natDegree+1)
  refine (Lp.coeFn_finsetSum A v).trans ?_
  filter_upwards [(eventually_all_finset A).mpr (fun i _ => hv i)] with t ht
  rw [Finset.sum_apply, Polynomial.eval_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ht i hi,← Real.exp_add,← Real.exp_nat_mul,
    show -((i:ℝ)+1)*b + -((i:ℝ)+1)*t = -(b+t) + i * (-(b+t)) by ring,
    Real.exp_add,mul_left_comm]

theorem vector_zero (p : Polynomial ℝ) : vector p 0 =
    ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • kernel ((i:ℝ)+1) := by
  simp [vector]

theorem approximate_test (T : ℝ) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ‖vector p 0 - test T b‖ ≤ ε * ‖kernel 1‖ ∧
      ‖vector p b‖ ≤ ε * ‖kernel 1‖ := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (tent T b)
    (tent_cont _ _).continuousOn ε hε
  have hq (t : ℝ) (ht : 0 ≤ t) :
      |Real.exp (-t) * p.eval (Real.exp (-t)) - pulse T b t| ≤ ε * Real.exp (-t) := by
    have he := hp (Real.exp (-t)) ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
    rw [pulse,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm ε]
    exact mul_le_mul_of_nonneg_left he.le (Real.exp_pos _).le
  refine ⟨p,Lp.norm_le_mul_norm_of_ae_le_mul ?_,Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  · filter_upwards [Lp.coeFn_sub (vector p 0) (test T b),vector_ae p 0,test_ae T b,
      kernel_ae zero_lt_one,show ∀ᵐ t ∂measure, 0 < t from ae_restrict_mem measurableSet_Ioi]
      with t h₁ h₂ h₃ h₄ ht
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄,zero_add,neg_one_mul,Real.norm_eq_abs,Real.norm_of_nonneg
      (Real.exp_pos _).le]
    exact hq t ht.le
  · filter_upwards [vector_ae p b,kernel_ae zero_lt_one,
      show ∀ᵐ t ∂measure, 0 < t from ae_restrict_mem measurableSet_Ioi] with t h₁ h₂ ht
    rw [h₁,h₂,neg_one_mul,Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le]
    have he := hq (b+t) (add_nonneg hb ht.le)
    rw [pulse_right (le_add_of_nonneg_right ht.le),sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (le_add_of_nonneg_left hb))) hε.le)

end BoundaryControl.Proof.HalfLine
