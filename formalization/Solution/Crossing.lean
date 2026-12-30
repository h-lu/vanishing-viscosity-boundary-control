module

public import Solution.TurningUniqueness

/-! Physical simple-root intervals and the exact change of independent variable. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


structure Crossing (M L y b h : ℝ) (q w : ℝ → ℝ) : Prop where
  one : 1 ≤ M
  hh : 0 < h
  lb : y < b
  rb : b < L
  qc : ContinuousOn q (Icc y L)
  wc : ContinuousOn w (Icc y L)
  dq : ∀ x ∈ Ioo y L, HasDerivAt q (w x) x
  dw : ∀ x ∈ Ioo y L, ∃ f, HasDerivAt w f x ∧ |f| * (L-y) ≤ M*w b
  zero : q b = 0
  slope : 0 < w b
  low : ∀ x ∈ Icc y L, |x-b| * w b ≤ M * |q x|
  high : ∀ x ∈ Icc y L, |w x| ≤ M*w b
  sign : ∀ x ∈ Icc y L, 0 ≤ (x-b)*q x

def scale (h k : ℝ) := (h^2/k)^((3:ℕ):ℝ)⁻¹
def rate (h k : ℝ) := h/scale h k
def leftLen (L b h k : ℝ) := (L-b)/scale h k
def rightLen (y b h k : ℝ) := (b-y)/scale h k
def coord (b h k t : ℝ) := b-scale h k*t
def pot (b h k : ℝ) (q : ℝ → ℝ) (t : ℝ) := q (coord b h k t)/(rate h k)^2
def grad (b h k : ℝ) (w : ℝ → ℝ) (t : ℝ) := -w (coord b h k t)/k

namespace Crossing

variable (C : Crossing M L y b h q w)


include C

theorem sp : 0 < scale h (w b) := Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos C.hh) C.slope) _
theorem rp : 0 < rate h (w b) := div_pos C.hh C.sp

theorem scale_cube : scale h (w b)^3 = h^2 / w b :=
  Real.rpow_inv_natCast_pow (div_pos (sq_pos_of_pos C.hh) C.slope).le (by decide)

theorem rate_sq : (rate h (w b))^2 = scale h (w b)*w b := by
  have hs := C.sp
  have hw := C.slope
  rw [rate,div_pow,div_eq_iff (by positivity)]
  linear_combination ((div_eq_iff hw.ne').mp C.scale_cube.symm)

theorem lp : 0 < leftLen L b h (w b) := div_pos (sub_pos.mpr C.rb) C.sp
theorem rp' : 0 < rightLen y b h (w b) := div_pos (sub_pos.mpr C.lb) C.sp

omit C in
theorem span :
    leftLen L b h (w b)+rightLen y b h (w b) = (L-y)/scale h (w b) := by
  unfold leftLen rightLen
  ring

theorem left : coord b h (w b) (-leftLen L b h (w b)) = L := by
  rw [coord,leftLen,mul_neg,mul_div_cancel₀ _ C.sp.ne']
  ring

theorem right : coord b h (w b) (rightLen y b h (w b)) = y := by
  rw [coord,rightLen,mul_div_cancel₀ _ C.sp.ne']
  ring

theorem maps : MapsTo (coord b h (w b))
    (Icc (-leftLen L b h (w b)) (rightLen y b h (w b))) (Icc y L) := by
  intro t ht
  have h₁ := mul_le_mul_of_nonneg_left ht.1 C.sp.le
  have h₂ := mul_le_mul_of_nonneg_left ht.2 C.sp.le
  constructor <;> unfold coord <;> linarith [show b-scale h (w b)*(-leftLen L b h (w b)) = L
    from C.left,show b-scale h (w b)*rightLen y b h (w b) = y from C.right]

theorem maps' : MapsTo (coord b h (w b))
    (Ioo (-leftLen L b h (w b)) (rightLen y b h (w b))) (Ioo y L) := by
  intro t ht
  have h₁ := mul_lt_mul_of_pos_left ht.1 C.sp
  have h₂ := mul_lt_mul_of_pos_left ht.2 C.sp
  constructor <;> unfold coord <;> linarith [show b-scale h (w b)*(-leftLen L b h (w b)) = L
    from C.left,show b-scale h (w b)*rightLen y b h (w b) = y from C.right]

omit C in
theorem coord_deriv (b h k t : ℝ) : HasDerivAt (coord b h k) (-scale h k) t := by
  simpa [coord] using! (((hasDerivAt_id' t).const_mul (scale h k)).const_sub b)

omit C in
theorem coord_cont (b h k : ℝ) : Continuous (coord b h k) :=
  continuous_iff_continuousAt.mpr fun t => (coord_deriv b h k t).continuousAt

end Crossing

end BoundaryControl.Proof.Turning
