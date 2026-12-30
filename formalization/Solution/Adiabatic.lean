module

public import Solution.GrowthComparison

/-! First-order correction to the rescaled position and velocity on either side of the zero. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


def theta (k d : ℝ) := d/(4*k)
def beta (k d : ℝ) := theta k d / Real.sqrt k
def betaD (k d f : ℝ) := (theta k f - 6*(theta k d)^2)/Real.sqrt k

theorem beta_deriv (hk : 0 < q x) (hd : HasDerivAt q (w x) x) (hf : HasDerivAt w f x) :
    HasDerivAt (fun t => beta (q t) (w t)) (betaD (q x) (w x) f) x := by
  have hp := Real.sqrt_pos_of_pos hk
  have h := (hf.div (hd.const_mul 4) (by positivity)).div (hd.sqrt hk.ne') hp.ne'
  convert h using 1 <;> try rfl
  simp only [Pi.div_apply,betaD,theta]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hk.le]
  ring

theorem correction_bound (hm : 1 ≤ M) (hk : 0 < k) (hp : (Real.sqrt k)⁻¹ ≤ M)
    (hr : 0 ≤ r) (hd : |d| ≤ M*r*k) (hf : |f| ≤ M*r^2*k) :
    |beta k d| ≤ M^2*r ∧ |betaD k d f|+|theta k d*beta k d| ≤ 8*M^3*r^2 := by
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have ht (s z : ℝ) (hs : 0 ≤ s) (hz : |z| ≤ M*s*k) : |theta k z| ≤ M*s := by
    rw [theta,abs_div,abs_of_pos (by positivity : 0 < 4*k),div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ M*s*k by positivity]
  have ha := ht _ _ hr hd
  have hb : |beta k d| ≤ M^2*r := by
    rw [beta,div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr (Real.sqrt_pos_of_pos hk))]
    exact (mul_le_mul ha hp (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨hb,?_⟩
  have hj : |theta k f - 6*theta k d^2| ≤ 7*M^2*r^2 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 6*theta k d^2)]
    have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at he
    linarith only [ht _ _ (sq_nonneg r) hf,he,
      mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide : 2 ≠ 0)) (sq_nonneg r)]
  rw [betaD,div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr (Real.sqrt_pos_of_pos hk)),abs_mul (theta k d)]
  exact (add_le_add (mul_le_mul hj hp (by positivity) (by positivity))
    (mul_le_mul ha hb (abs_nonneg _) (by positivity))).trans_eq (by ring)

def position (k u : ℝ) := Real.sqrt (Real.sqrt k)*u
def velocity (k v : ℝ) := v/Real.sqrt (Real.sqrt k)

theorem balanced_deriv (hk : 0 < q x) (hd : HasDerivAt q d x)
    (hu : HasDerivAt u (v x) x) (hv : HasDerivAt v (s*q x*u x) x) :
    HasDerivAt (fun t => position (q t) (u t))
      (Real.sqrt (q x)*velocity (q x) (v x)+theta (q x) d*position (q x) (u x)) x ∧
    HasDerivAt (fun t => velocity (q t) (v t))
      (s*Real.sqrt (q x)*position (q x) (u x)-theta (q x) d*velocity (q x) (v x)) x := by
  have hp := Real.sqrt_pos_of_pos hk
  have hz := Real.sqrt_pos_of_pos hp
  have hr := (hd.sqrt hk.ne').sqrt hp.ne'
  have hs := Real.sq_sqrt hk.le
  have hs' := Real.sq_sqrt hp.le
  constructor
  · convert hr.mul hu using 1 <;> try rfl
    unfold position velocity theta
    field_simp
    rw [hs']
    ring_nf
    rw [hs]
  convert hv.div hr hz.ne' using 1 <;> try rfl
  unfold position velocity theta
  field_simp
  rw [hs']
  ring_nf
  rw [show Real.sqrt (q x)^4 = q x^2 by rw [show 4 = 2*2 by rfl,pow_mul,hs],hs]
  ring

end BoundaryControl.Proof.Turning
