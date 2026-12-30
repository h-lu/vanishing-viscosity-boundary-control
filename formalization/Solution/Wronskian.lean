module

public import Solution.Parseval

/-! The Dirichlet determinant has exactly the real modal zeros. A Wronskian evaluates its derivative using both endpoint derivatives. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E : ℝ} {a c u v : ℝ → ℝ} {z : ℂ}


theorem complex_primitive {f g : ℝ → ℂ} (hL : 0 < L)
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (g x) x) :
    (∫ x, g x ∂dx L) = f L - f 0 := by
  rw [dx,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hL.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hf hd
    (hg.intervalIntegrable_of_Icc hL.le)

theorem wronskian {q : ℝ → ℝ} {w : ℂ} {f g F G : ℝ → ℂ} (hL : 0 < L) (hh : 0 < h)
    (hs : System L h q z f g) (hr : System L h q w F G) :
    (z-w) * (∫ x, F x * f x ∂dx L) =
      (↑h * (f L * G L - g L * F L)) - (↑h * (f 0 * G 0 - g 0 * F 0)) := by
  rw [← integral_const_mul]
  apply complex_primitive hL (f := fun x => ↑h * (f x * G x - g x * F x))
    (continuousOn_const.mul ((hs.fc.mul hr.gc).sub (hs.gc.mul hr.fc)))
    (continuousOn_const.mul (hr.fc.mul hs.fc))
  intro t ht
  convert ((((hs.df t ht).mul (hr.dg t ht)).sub
    ((hs.dg t ht).mul (hr.df t ht))).const_mul (↑h:ℂ)) using 1
  simp only [Pi.mul_apply]
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring

def Level.rightFlux (i : Level L a c h) := h * D L i.φ L

namespace Medium

variable (H : Medium L a c h)

def det (z : ℂ) := H.Y z L
def coeff (i : Level L a c h) (z : ℂ) := ∫ x, (i.φ x:ℂ) * H.Y z x ∂dx L

theorem det_entire : Differentiable ℂ H.det := H.Y_entire L

theorem coeff_continuous (i : Level L a c h) : Continuous (H.coeff i) := by
  let w := IccExtend H.hL.le (fun x => i.φ x)
  have hw : Continuous w := continuous_IccExtend_iff.mpr i.cont.domRestrict
  have hf : Continuous (Function.uncurry (fun (z : ℂ) x => (w x:ℂ)*H.Y z x)) :=
    (Complex.continuous_ofReal.comp (hw.comp continuous_snd)).mul H.Y_joint
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 L).congr
  intro z
  rw [coeff,dx,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le H.hL.le]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le H.hL.le]
  intro x hx
  simp only [show w x = i.φ x from IccExtend_of_mem H.hL.le _ hx]

theorem relation (i : Level L a c h) (z : ℂ) :
    (z-↑i.energy)*H.coeff i z = h * H.det z * i.rightFlux := by
  have he := wronskian H.hL H.hh (H.system z) (mode_system H i.mode)
  simpa only [i.right,i.left,Complex.ofReal_zero,mul_zero,sub_zero,H.Y_zero,zero_mul,
    mul_assoc,Level.rightFlux,det,coeff] using he

theorem level_zero (i : Level L a c h) : H.det i.energy = 0 := by
  have he := H.level_eq i (right_mem_Icc.mpr H.hL.le)
  rw [i.right,Complex.ofReal_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Complex.ofReal_ne_zero.mpr (i.flux_ne H))

theorem det_zero_iff (z : ℂ) : H.det z = 0 ↔ ∃ i : Level L a c h, z = ↑i.energy := by
  refine ⟨?_,by rintro ⟨i,rfl⟩; exact H.level_zero i⟩
  intro hz
  by_contra! hn
  apply H.Y_nontrivial z
  apply H.total_complex (H.system z).fc
  intro i
  have he := H.relation i z
  rw [hz,mul_zero,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hn i))

theorem coeff_self (i : Level L a c h) :
    (i.flux:ℂ) * H.coeff i i.energy = 1 := by
  rw [coeff,← integral_const_mul]
  calc
    _ = ∫ x, (↑(i.φ x*i.φ x):ℂ) ∂dx L := by
      apply integral_congr_ae
      filter_upwards [ae_Icc L] with t ht
      rw [mul_left_comm,← H.level_eq i ht,Complex.ofReal_mul]
    _ = 1 := by rw [integral_complex_ofReal,show ∫ x, i.φ x*i.φ x ∂dx L = 1 from i.norm,
      Complex.ofReal_one]

theorem residue_eq (i : Level L a c h) :
    (h:ℂ) * i.flux * i.rightFlux * deriv H.det i.energy = 1 := by
  let A : ℂ := h * (i.flux:ℂ) * i.rightFlux
  have hd := (H.det_entire (↑i.energy)).hasDerivAt.tendsto_slope.const_mul A
  have hc := ((H.coeff_continuous i).continuousAt (x := ↑i.energy)).continuousWithinAt
    (s := {(↑i.energy:ℂ)}ᶜ)
  have ht := (show Tendsto _ _ _ from hc).const_mul (i.flux:ℂ)
  rw [H.coeff_self] at ht
  refine tendsto_nhds_unique (hd.congr' ?_) ht
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ↑i.energy)
  change A * slope H.det (↑i.energy) z = _
  rw [slope_def_field,H.level_zero,sub_zero,← mul_div_assoc,div_eq_iff (sub_ne_zero.mpr hz)]
  unfold A
  linear_combination -(i.flux:ℂ) * H.relation i z

end Medium

end BoundaryControl.Proof.Spectrum
