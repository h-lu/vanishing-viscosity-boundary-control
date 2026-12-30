module

public import Solution.Triangle

/-! Closing the contour at infinity and summing the identities for a finite set of poles. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Contour

open Complex
open HalfLine Spectrum

variable {d E R T t h : ℝ} {u p z : ℂ} {f g : ℂ → ℂ}


structure Decays (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  decay : ∃ C a : ℝ, 0 < a ∧ ∀ z : ℂ, |z.im| ≤ z.re → ‖f z‖ ≤ Real.exp (C - a*z.re)

def damp (T : ℝ) (z : ℂ) := Complex.exp (-z * T)

theorem damp_norm (T : ℝ) (z : ℂ) : ‖damp T z‖ = Real.exp (-z.re*T) := by
  simp [damp,Complex.norm_exp]

theorem damp_real (T E : ℝ) : damp T E = (Real.exp (-E*T) : ℂ) := by
  simp [damp]

theorem damp_decays (ht : 0 < T) : Decays (damp T) := by
  refine ⟨by unfold damp; fun_prop,0,T,ht,fun z _ => ?_⟩
  rw [damp_norm,zero_sub,mul_comm T,neg_mul]

theorem damp_growth (ht : 0 < T) (hg : Differentiable ℂ g)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z, ‖g z‖ ≤ Real.exp (C+ε*‖z‖)) :
    Decays (fun z => damp T z * g z) := by
  obtain ⟨C,hC⟩ := hb (T/4) (by positivity)
  refine ⟨(damp_decays ht).entire.mul hg,C,T/2,by positivity,fun z hz => ?_⟩
  have hp := (abs_nonneg z.im).trans hz
  have hz' : ‖z‖ ≤ 2*z.re := by
    have h := norm_add_le (z.re:ℂ) (z.im * I)
    rw [re_add_im,norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hp] at h
    linarith
  rw [norm_mul,damp_norm]
  apply (mul_le_mul_of_nonneg_left (hC z) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hz' ht.le]

theorem wall_tendsto (hf : Decays f) (hd : 0 < d) (he : d < E) :
    Tendsto (fun R => wall d R (fun z => f z / (↑E-z))) atTop (𝓝 0) := by
  obtain ⟨C,a,ha,hf⟩ := hf.decay
  have ht : Tendsto (fun R : ℝ => 4 * Real.exp (C-a*R)) atTop (𝓝 0) := by
    have hm : Tendsto (fun R : ℝ => C-a*R) atTop atBot :=
      tendsto_atBot.mpr fun b => by
        filter_upwards [eventually_ge_atTop ((C-b)/a)] with R hR
        linarith [(div_le_iff₀ ha).mp hR]
    simpa using (Real.tendsto_exp_atBot.comp hm).const_mul 4
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (2*(E-d))] with R hR
  have hpos : 0 < R := by linarith
  have hv (t : ℝ) (ht : t ∈ uIoc (-R) R) :
      ‖I * (f (path ↑(d+R) I t) / (↑E - path ↑(d+R) I t))‖ ≤ Real.exp (C-a*R)/(R/2) := by
    rw [uIoc_of_le (by linarith : -R ≤ R)] at ht
    let z := path ↑(d+R) I t
    have h₁ : z.re = d+R := by simp [z,path]
    have h₂ : z.im = t := by simp [z,path]
    have hle : R/2 ≤ ‖(E:ℂ) - z‖ := by
      apply le_trans _ (abs_re_le_norm _)
      rw [sub_re,ofReal_re,h₁]
      exact le_abs.mpr (.inr (by linarith))
    rw [norm_mul,norm_I,one_mul,norm_div]
    apply div_le_div₀ (Real.exp_pos _).le _ (by positivity) hle
    apply (hf z (by rw [h₁,h₂]; exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)).trans
    rw [Real.exp_le_exp,h₁]
    nlinarith
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hv).trans_eq
  rw [abs_of_pos (by linarith : 0 < R - -R)]
  field_simp
  ring

theorem wing_pole (hf : Decays f) (hd : 0 < d) (he : d < E) :
    Tendsto (fun R => wing d R (fun z => f z / (↑E-z))) atTop (𝓝 (residue * f E)) := by
  have ht := (tendsto_const_nhds (x := residue * f E)).add (wall_tendsto hf hd he)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (E-d)] with R hR
  exact (sub_eq_iff_eq_add.mp (loop_formula hd he (by linarith : E < d+R) hf.entire)).symm


variable {ι : Type} {S : Finset ι} {w b : ι → ℝ}

theorem arc_sum (hf : Decays f) (hw : ∀ i ∈ S, d < w i) (b : ι → ℝ)
    (hr : 0 ≤ R) (hu : ∀ t ≥ 0, Ray d t (path d u t)) :
    arc d u 0 R (fun z => f z * cauchy S w b z) =
      ∑ i ∈ S, (b i:ℂ) * arc d u 0 R (fun z => f z / (↑(w i)-z)) := by
  have ht (i : ι) (hi : i ∈ S) :
      IntervalIntegrable (fun t => (b i:ℂ) * (u * (f (path d u t) / (↑(w i) - path d u t))))
      volume 0 R := by
    apply IntervalIntegrable.const_mul
    refine arc_integrable hf.entire.continuous ?_
    intro t ht
    rw [uIcc_of_le hr] at ht
    exact (hu t ht.1).ne (hw i hi)
  unfold arc
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum ht]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [cauchy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wing_sum (hf : Decays f) (hd : 0 < d) (hw : ∀ i ∈ S, d < w i) (b : ι → ℝ) :
    Tendsto (fun R => wing d R (fun z => f z * cauchy S w b z)) atTop
      (𝓝 (residue * ∑ i ∈ S, (b i:ℂ) * f (w i))) := by
  have ht := tendsto_finsetSum S (fun i hi =>
    (wing_pole hf hd (hw i hi)).const_mul (b i:ℂ))
  have eq : (∑ i ∈ S, (b i:ℂ) * (residue * f (w i))) =
      residue * ∑ i ∈ S, (b i:ℂ) * f (w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  simp only [wing,arc_sum hf hw b hR (fun _ ht => upper hd ht),
    arc_sum hf hw b hR (fun _ ht => lower hd ht),mul_sub,Finset.sum_sub_distrib]

end BoundaryControl.Proof.Contour
