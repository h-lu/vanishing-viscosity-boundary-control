module

public import Solution.CutParseval

/-! A Green identity for a one-sided complex test, retaining both traces at the cut. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}


structure Test (L y h : ℝ) (q : ℝ → ℝ) (ζ : ℂ) (F G R : ℝ → ℂ) : Prop where
  fc : ContinuousOn F (Icc 0 L)
  gc : ContinuousOn G (Icc 0 L)
  rc : ContinuousOn R (Icc 0 L)
  left : F y = 1
  right : F L = 0
  df : ∀ x ∈ Ioo y L, HasDerivAt F (G x/(h:ℂ)) x
  dg : ∀ x ∈ Ioo y L, HasDerivAt G (((q x-ζ)*F x-R x)/(h:ℂ)) x

def jump (i : Level L a c h) (y : ℝ) (ζ : ℂ) :=
  (↑(h*D L i.φ y):ℂ) - (i.φ y:ℂ)*ζ

variable {P : ℝ → ℂ}

theorem wronskian (H : Medium L a c h) (hy : y ∈ Icc 0 L) (i : Level L a c h)
    (hf : Test L y h (Q L a c h) ζ F G P) :
    ((i.energy:ℂ)-ζ)*coefficient y i F - coefficient y i P =
      (h:ℂ)*jump i y (G y) := by
  let W := i.flow H
  let t := fun x => ((h:ℂ)*((i.φ x:ℂ)*G x-↑(h*D L i.φ x)*F x))
  have hi := Icc_subset_Icc_left hy.1 (b := L)
  have hj := continuous_ofReal.comp_continuousOn i.cont
  have hk := continuous_ofReal.comp_continuousOn W.vc
  have hc : ContinuousOn t (Icc y L) :=
    (continuousOn_const.mul ((hj.mul hf.gc).sub (hk.mul hf.fc))).mono hi
  have h₁ : ContinuousOn (fun x => ((i.energy:ℂ)-ζ)*((i.φ x:ℂ)*F x)) (Icc y L) :=
    (continuousOn_const.mul (hj.mul hf.fc)).mono hi
  have h₂ : ContinuousOn (fun x => (i.φ x:ℂ)*P x) (Icc y L) :=
    (hj.mul hf.rc).mono hi
  have hd (x : ℝ) (hx : x ∈ Ioo y L) :
      HasDerivAt t (((i.energy:ℂ)-ζ)*((i.φ x:ℂ)*F x)-(i.φ x:ℂ)*P x) x := by
    have hd := Ioo_subset_Ioo_left hy.1 hx
    have hr := (((W.du _ hd).ofReal_comp.mul (hf.dg x hx)).sub
      ((W.dv _ hd).ofReal_comp.mul (hf.df x hx))).const_mul (h:ℂ)
    convert hr using 1
    simp only [ofReal_div,ofReal_mul,ofReal_sub]
    have hh : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr H.hh.ne'
    field_simp
    ring
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2 hc hd
    ((h₁.sub h₂).intervalIntegrable_of_Icc (μ := volume) hy.2)
  rw [coefficient,coefficient,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable_of_Icc hy.2)
      (h₂.intervalIntegrable_of_Icc hy.2),hi']
  simp only [t,jump,hf.left,hf.right,i.right,ofReal_zero]
  ring

end BoundaryControl.Proof.Endpoint.Wave
