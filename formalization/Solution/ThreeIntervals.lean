module

public import Solution.ResponseIntegral

/-! A real variable estimate localizing the weighted integral to the observation time and its immediate right. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


variable {b q U V C : ℝ}

/-- A uniform bound on the first two intervals and a decreasing exponential
on the last one. -/
private theorem integral_three {f : ℝ → ℝ} (ht : 0 ≤ T) (hs : T ≤ s)
    (hi : IntegrableOn f (Ioi 0) volume)
    (hl : ∀ t ∈ Ioc 0 T, f t ≤ U) (hm : ∀ t ∈ Ioc T s, f t ≤ V)
    (hr : ∀ t ∈ Ioi s, f t ≤ U*Real.exp (-(t-s))) :
    (∫ t in Ioi (0:ℝ), f t) ≤ T*U + ((s-T)*V+U) := by
  have h₁ := hi.mono_set (show Ioc 0 T ⊆ Ioi (0:ℝ) from Ioc_subset_Ioi_self)
  have h₂ := hi.mono_set (Ioi_subset_Ioi ht)
  have h₃ := h₂.mono_set (show Ioc T s ⊆ Ioi T from Ioc_subset_Ioi_self)
  have h₄ := h₂.mono_set (Ioi_subset_Ioi hs)
  rw [← Ioc_union_Ioi_eq_Ioi ht,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂,
    ← Ioc_union_Ioi_eq_Ioi hs,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₃ h₄]
  apply add_le_add
  · apply (setIntegral_mono_on h₁ (integrableOn_const (measure_Ioc_lt_top.ne))
      measurableSet_Ioc hl).trans_eq
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht,smul_eq_mul]
  apply add_le_add
  · apply (setIntegral_mono_on h₃ (integrableOn_const (measure_Ioc_lt_top.ne))
      measurableSet_Ioc hm).trans_eq
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hs),smul_eq_mul]
  have hv : IntegrableOn (fun t => U*Real.exp s * Real.exp (-1*t)) (Ioi s) volume :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) s) _
  apply (setIntegral_mono_on h₄ hv measurableSet_Ioi ?_).trans_eq
  · rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0),neg_one_mul,
      Real.exp_neg]
    field_simp
  · intro t hx
    rw [mul_assoc,← Real.exp_add,show s+-1*t = -(t-s) by ring]
    exact hr _ hx

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}


variable (G : Gapped L a c h)
include G

theorem integral_upper (hi : i ∉ S) (hr : 0 < r) (B : Lift L a c h r)
    (ht : 0 ≤ T) (hs : T ≤ s)
    (hb : h ≤ b) (hbd : b < d) (hdD : h ≤ D-d)
    (he : ∀ j ∈ insert i S, D < j.energy) (hf : h ≤ i.energy-D)
    (hl : logProduct S b+(d-b)*T ≤ q) (hu : logProduct S D-(D-d)*s ≤ q)
    (hc : cost L a c h T ≤ ENNReal.ofReal (Real.exp ((q-d*s)/h))) :
    (∫ t in Ioi (0:ℝ), weighted S i r d t) ≤
      (T+(s-T)*Real.sqrt L+1)*Real.exp (q/h) := by
  have hh := G.hh
  have hd := (hh.trans_le hb).trans hbd
  have hs' := lt_of_sub_pos (hh.trans_le hdD)
  have hv (j : Level L a c h) (hj : j ∈ insert i S) := hs'.trans (he _ hj)
  apply le_trans (integral_three ht hs (weighted_integrable hh r hv)
    (U := Real.exp (q/h)) (V := Real.sqrt L*Real.exp (q/h)) ?_ ?_ ?_)
  · exact le_of_eq (by ring)
  · intro t hx
    have h₁ := response_regular G hi hb hx.1.le hr (fun j hj => hbd.trans (hv j hj))
      (show h ≤ i.energy-b by linarith)
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) (Real.exp_pos (d*t/h)).le).trans
    rw [← Real.exp_add,← add_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by
      linarith [mul_le_mul_of_nonneg_left hx.2 (sub_pos.mpr hbd).le]) hh.le)
  · intro t hx
    have h₂ := response_bound G ht hx.1.le hr B (Real.exp_pos _).le hc S i
      (show h ≤ i.energy by linarith)
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) (Real.exp_pos (d*t/h)).le).trans
    rw [← mul_assoc,← Real.exp_add,← add_div,mul_comm _ (Real.sqrt L)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left hx.2 hd.le]) hh.le)) (Real.sqrt_nonneg _)
  · intro t hx
    have ht' : s < t := hx
    have h₃ := response_regular G hi (show h ≤ D by linarith)
      (ht.trans (hs.trans ht'.le)) hr he hf
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₃) (Real.exp_pos (d*t/h)).le).trans
    rw [← Real.exp_add,← add_div,← Real.exp_add,Real.exp_le_exp,div_le_iff₀ hh,
      add_mul,div_mul_cancel₀ _ hh.ne']
    linarith [mul_le_mul_of_nonneg_right hdD (sub_nonneg.mpr ht'.le)]

end BoundaryControl.Proof.Spectrum.Forward
