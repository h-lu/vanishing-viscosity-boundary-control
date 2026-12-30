module

public import Solution.CriticalEnvelope

/-! Constant-coefficient comparison for the complex initial value problem in the left boundary layer. -/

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

variable {q : ℝ} {k : ℂ}


def freeze (q h x : ℝ) := Real.exp (-q*x/h)
def phase (k : ℂ) (q h x : ℝ) := Complex.exp ((k-q)*x/h)
def run (k : ℂ) (q h x t : ℝ) := Complex.exp ((k*(x-t)-q*x)/h)

theorem run_bound (hh : 0 < h) (hk : k.re ≤ q) (ht : t ≤ x) :
    ‖run k q h x t‖ ≤ freeze q h t := by
  rw [run,freeze,Complex.norm_exp,Real.exp_le_exp,Complex.div_ofReal_re,
    Complex.sub_re,← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_im,mul_zero,
    Complex.ofReal_re,sub_zero,← Complex.ofReal_mul,Complex.ofReal_re,
    div_le_div_iff_of_pos_right hh]
  linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr ht)]

theorem run_diff (k : ℂ) (q h x t : ℝ) :
    HasDerivAt (run k q h x) (run k q h x t * (-k/h)) t := by
  have hd := (((((hasDerivAt_id' t).ofReal_comp.const_sub (x:ℂ)).const_mul k).sub_const
    ((q:ℂ)*x)).div_const (h:ℂ)).cexp
  simpa only [Complex.ofReal_one,mul_neg,mul_one] using! hd

theorem frozen_step (H : Medium L a c h) (hk : k.re ≤ q) (hx : x ∈ Icc 0 L)
    (hb : ∀ t ∈ Icc 0 x, freeze q h t * ‖H.Y z t‖ ≤ M)
    (he : ∀ t ∈ Icc 0 x, ‖(Q L a c h t:ℂ) - z - k^2‖ ≤ K) :
    ‖freeze q h x * (H.U z x + k*H.Y z x) - phase k q h x‖ ≤ K*M*x/h := by
  let f := fun t : ℝ => run k q h x t * (H.U z t + k*H.Y z t)
  let g := fun t : ℝ => run k q h x t * (((Q L a c h t:ℂ) - z - k^2)/h * H.Y z t)
  have hr : Continuous (run k q h x) := by unfold run; fun_prop
  have s := H.system z
  have hf : ContinuousOn f (Icc 0 L) :=
    hr.continuousOn.mul (s.gc.add (continuousOn_const.mul s.fc))
  have hg : ContinuousOn g (Icc 0 L) :=
    hr.continuousOn.mul (((((Complex.continuous_ofReal.comp_continuousOn H.cont).sub
      continuousOn_const).sub continuousOn_const).div_const _).mul s.fc)
  have hd (t) (ht : t ∈ Ioo 0 x) : HasDerivAt f (g t) t := by
    have ht' : t ∈ Ioo 0 L := ⟨ht.1,ht.2.trans_le hx.2⟩
    convert (run_diff k q h x t).mul ((s.dg t ht').add ((s.df t ht').const_mul k)) using 1
    simp only [g,Pi.add_apply]
    ring
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hf.mono hi)
    hd ((hg.mono hi).intervalIntegrable_of_Icc hx.1)
  have hv : f x = freeze q h x * (H.U z x + k*H.Y z x) := by
    unfold f run freeze
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  have hw : f 0 = phase k q h x := by
    simp only [f,run,H.U_zero,H.Y_zero,mul_zero,add_zero,mul_one,Complex.ofReal_zero,sub_zero,
      phase,sub_mul]
  rw [← hv,← hw,← hu]
  have h₁ (t) (ht : t ∈ uIoc 0 x) : ‖g t‖ ≤ K*M/h := by
    rw [uIoc_of_le hx.1] at ht
    have ht' := Ioc_subset_Icc_self ht
    have hh := H.hh
    have hk' := (norm_nonneg _).trans (he _ ht')
    rw [show g t = _ from rfl,norm_mul,norm_mul,norm_div,Complex.norm_of_nonneg hh.le]
    calc
      _ = ‖(Q L a c h t:ℂ)-z-k^2‖ * (‖run k q h x t‖ * ‖H.Y z t‖)/h := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (he _ ht')
        ((mul_le_mul_of_nonneg_right (run_bound hh hk ht.2) (norm_nonneg _)).trans
          (hb _ ht')) (by positivity) hk') hh.le
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h₁).trans_eq
  rw [sub_zero,abs_of_nonneg hx.1]
  ring

end BoundaryControl.Proof.Critical
