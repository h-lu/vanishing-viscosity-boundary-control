module

public import Solution.FluxTest

/-! A decaying quadratic-phase wave cut at an allowed point and vanishing at the right boundary. -/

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


variable {p j : ℂ}

def phaseD (p j : ℂ) (t : ℝ) : ℂ := p+j*t
def beam (h y : ℝ) (p j : ℂ) (x : ℝ) :=
  exp ((p*(x-y:ℝ)+j*(x-y:ℝ)^2/2)/h)
def taper (L y x : ℝ) := 1-(x-y)/(L-y)
def wave (L h y : ℝ) (p j : ℂ) (x : ℝ) :=
  (taper L y x:ℂ)*beam h y p j x
def momentum (L h y : ℝ) (p j : ℂ) (x : ℝ) :=
  (((taper L y x:ℂ)*phaseD p j (x-y) - (h:ℂ)/(L-y:ℝ)) * beam h y p j x)
def residue (L h y : ℝ) (q : ℝ → ℝ) (ζ p j : ℂ) (x : ℝ) :=
  ((taper L y x:ℂ)*(q x-ζ-phaseD p j (x-y)^2-h*j) +
    2*(h:ℂ)/(L-y:ℝ)*phaseD p j (x-y))*beam h y p j x

theorem beam_deriv (h y x : ℝ) (p j : ℂ) :
    HasDerivAt (beam h y p j) (beam h y p j x*phaseD p j (x-y)/h) x := by
  have hd := ((hasDerivAt_id' x).sub_const y).ofReal_comp
  have he := (((hd.const_mul p).add (((hd.pow 2).const_mul j).div_const 2)).div_const h).cexp
  convert he using 1 <;> try rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,ofReal_one,Pi.add_apply,Pi.pow_apply,
    phaseD,beam]
  ring

theorem cut_test (hh : 0 < h) (hy : y < L) (hq : ContinuousOn q (Icc 0 L))
    (ζ p j : ℂ) :
    Test L y h q ζ (wave L h y p j) (momentum L h y p j) (residue L h y q ζ p j) := by
  have hg : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have ht (x : ℝ) : HasDerivAt (fun t => (taper L y t:ℂ)) (-1/((L-y:ℝ):ℂ)) x := by
    simpa only [neg_div,ofReal_neg,ofReal_div,ofReal_one] using!
      ((((hasDerivAt_id' x).sub_const y).div_const (L-y)).const_sub 1).ofReal_comp
  have hf (x : ℝ) : HasDerivAt (fun t => phaseD p j (t-y)) j x := by
    simpa only [ofReal_one,mul_one,phaseD] using!
      ((((hasDerivAt_id' x).sub_const y).ofReal_comp.const_mul j).const_add p)
  have hc := sub_pos.mpr hy
  have hz : ((L-y:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  constructor
  · unfold wave taper beam
    fun_prop
  · unfold momentum taper phaseD beam
    fun_prop
  · unfold residue taper phaseD beam
    fun_prop
  · simp [wave,taper,beam]
  · simp [wave,taper,hc.ne']
  · intro x _
    convert (ht x).mul (beam_deriv h y x p j) using 1 <;> try rfl
    unfold momentum
    field_simp
    ring
  · intro x _
    have hd := (((ht x).mul (hf x)).sub_const ((h:ℂ)/((L-y:ℝ):ℂ))).mul (beam_deriv h y x p j)
    convert hd using 1 <;> try rfl
    simp only [Pi.mul_apply,wave,residue]
    field_simp
    ring

theorem momentum_cut (L h y : ℝ) (p j : ℂ) : momentum L h y p j y = p - (h:ℂ)/(L-y:ℝ) := by
  simp [momentum,taper,phaseD,beam]

end BoundaryControl.Proof.Endpoint.Wave
