module

public import Solution.Wave

/-! The spatial initial value problem in the exact conjugated potential, including the normalization at the controlled end. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E : ℝ} {z : ℂ} {a c q u : ℝ → ℝ} {f g : ℝ → ℂ}


structure System (L h : ℝ) (q : ℝ → ℝ) (z : ℂ) (f g : ℝ → ℂ) : Prop where
  fc : ContinuousOn f (Icc 0 L)
  gc : ContinuousOn g (Icc 0 L)
  df : ∀ x ∈ Ioo 0 L, HasDerivAt f ((h:ℂ)⁻¹ * g x) x
  dg : ∀ x ∈ Ioo 0 L, HasDerivAt g ((h:ℂ)⁻¹ * (q x-z) * f x) x

theorem System.sub_mul {F G : ℝ → ℂ} (s : System L h q z f g) (r : System L h q z F G)
    (b : ℂ) : System L h q z (fun x => f x - b*F x) (fun x => g x - b*G x) where
  fc := s.fc.sub (continuousOn_const.mul r.fc)
  gc := s.gc.sub (continuousOn_const.mul r.gc)
  df x hx := by
    convert (s.df x hx).sub ((r.df x hx).const_mul b) using 1
    ring
  dg x hx := by
    convert (s.dg x hx).sub ((r.dg x hx).const_mul b) using 1
    ring

theorem mode_system (H : Medium L a c h) (hu : Mode L a c h E u) :
    System L h (Q L a c h) E (fun x => (u x:ℂ)) (fun x => (↑(h*D L u x):ℂ)) where
  fc := Complex.continuous_ofReal.comp_continuousOn hu.1.continuousOn
  gc := Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (D_cont H.hL hu.1))
  df x hx := by
    convert (D_at hu.1 hx).ofReal_comp using 1
    rw [Complex.ofReal_mul,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr H.hh.ne')]
  dg x hx := by
    convert ((DD_at hu.1 hx).const_mul h).ofReal_comp using 1
    norm_cast
    have := H.hh
    field_simp
    linarith [mode_ode hu hx]

namespace Medium

open Volterra

variable (H : Medium L a c h)

def potential : Curve L :=
  ⟨fun x => (Q L a c h x:ℂ), Complex.continuous_ofReal.comp H.cont.domRestrict⟩

def Y (z : ℂ) := extc H.hL (wave H.hL h H.potential z).1
def U (z : ℂ) := extc H.hL (wave H.hL h H.potential z).2

theorem Y_entire (x : ℝ) : Differentiable ℂ (fun z => H.Y z x) :=
  (ContinuousMap.evalCLM ℂ (M := ℂ) (projIcc 0 L H.hL.le x)).differentiable.comp
    (wave_diff H.hL h H.potential).fst

theorem U_entire (x : ℝ) : Differentiable ℂ (fun z => H.U z x) :=
  (ContinuousMap.evalCLM ℂ (M := ℂ) (projIcc 0 L H.hL.le x)).differentiable.comp
    (wave_diff H.hL h H.potential).snd

private theorem Y_eq (z : ℂ) : H.Y z =
    extc H.hL (K H.hL ((h:ℂ)⁻¹ • (wave H.hL h H.potential z).2)) := by
  unfold Y
  conv => lhs; rw [wave_eq]
  simp [step]

private theorem U_eq (z : ℂ) : H.U z =
    fun x => 1 + extc H.hL (K H.hL (((h:ℂ)⁻¹ • (H.potential-z • (1:Curve L))) *
      (wave H.hL h H.potential z).1)) x := by
  unfold U
  conv => lhs; rw [wave_eq]
  rfl

theorem Y_zero (z : ℂ) : H.Y z 0 = 0 := by
  rw [H.Y_eq,extc_eq _ _ (left_mem_Icc.mpr H.hL.le),K_apply]
  exact intervalIntegral.integral_same

theorem U_zero (z : ℂ) : H.U z 0 = 1 := by
  simp only [H.U_eq,extc_eq _ _ (left_mem_Icc.mpr H.hL.le),K_apply,intervalIntegral.integral_same,
    add_zero]

theorem system (z : ℂ) : System L h (Q L a c h) z (H.Y z) (H.U z) where
  fc := (extc_cont _ _).continuousOn
  gc := (extc_cont _ _).continuousOn
  df x hx := by
    rw [H.Y_eq]
    exact (K_deriv H.hL ((h:ℂ)⁻¹ • (wave H.hL h H.potential z).2)
      (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  dg x hx := by
    rw [H.U_eq]
    have hd := ((K_deriv H.hL (((h:ℂ)⁻¹ • (H.potential-z • (1:Curve L))) *
      (wave H.hL h H.potential z).1) (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).const_add 1
    rw [extc_eq H.hL _ (Ioo_subset_Icc_self hx)] at hd
    rw [Y,extc_eq H.hL _ (Ioo_subset_Icc_self hx)]
    simpa only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,smul_eq_mul,mul_one] using! hd

end Medium

end BoundaryControl.Proof.Spectrum
