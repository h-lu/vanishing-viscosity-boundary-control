module

public import Solution.Weights

/-! Pointwise absorption of the original drift and zero-order coefficient. The two integrations by parts are kept separate from this scalar inequality. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Carleman


def bulk (h k r g p v vx : ℝ) : ℝ :=
  4*h^2*r*vx^2 + r^3*(4*h^2*g^2 - 4*h*k*g^2 - 2*k^2*p)*v^2

variable {L T h k r g p M a b : ℝ}

private theorem bulk_lower (hh : 0 < h) (hr : 1 ≤ r) (hg : 1 ≤ g)
    (hk : 4*k ≤ h) (hp : 2*k^2*p ≤ h^2) (hm : 8*M^2 ≤ h^2*r) (v vx : ℝ) :
    4*M^2*vx^2 + 16*M^2*r^2*g^2*v^2 ≤ bulk h k r g p v vx := by
  have hr0 := zero_le_one.trans hr
  have hg2 : 1 ≤ g^2 := by nlinarith
  have hkg := mul_le_mul_of_nonneg_right hk (mul_nonneg hh.le (sq_nonneg g))
  have hsg := mul_le_mul_of_nonneg_left hg2 (sq_nonneg h)
  have hc : 2*h^2*g^2 ≤ 4*h^2*g^2 - 4*h*k*g^2 - 2*k^2*p := by linarith
  unfold bulk
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [sq_nonneg M]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ (2*(h^2*r))*r^2*g^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = r^3*(2*h^2*g^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (pow_nonneg hr0 _)

private theorem drift_bound (hr : 1 ≤ r) (hg : 1 ≤ g) (hM : 0 < M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (v vx : ℝ) :
    2 * (a*vx + (a*r*g + b)*v)^2 ≤
      4*M^2*vx^2 + 16*M^2*r^2*g^2*v^2 := by
  have hr0 := zero_le_one.trans hr
  have hg0 := zero_le_one.trans hg
  have h1 : |a*r*g + b| ≤ 2*M*r*g := by
    calc
      _ ≤ |a*r*g| + |b| := abs_add_le _ _
      _ = |a| * r*g + |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hg0]
      _ ≤ M*r*g + M := by gcongr
      _ ≤ 2*M*r*g := by
        have h2 : M ≤ M*r*g := (le_mul_of_one_le_right hM.le hr).trans
          (le_mul_of_one_le_right (mul_nonneg hM.le hr0) hg)
        linarith
  have h2 : a^2 ≤ M^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have h3 : (a*r*g + b)^2 ≤ (2*M*r*g)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg vx)
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg v)
  nlinarith only [h4, h5, sq_nonneg (a*vx - (a*r*g + b)*v)]

theorem absorb (W : Weight L T h) {t x : ℝ} (ht : t < T) (ht0 : 0 ≤ t)
    (hx : x ∈ Icc 0 L) (ha : |a| ≤ W.M) (hb : |b| ≤ W.M)
    (v vx : ℝ) :
    2 * (a*vx + (a*W.r t*grad L x + b)*v)^2 ≤
      bulk h W.k (W.r t) (grad L x) (phase L x) v vx := by
  have hp : 2 * W.k^2 * phase L x ≤ h^2 :=
    (mul_le_mul_of_nonneg_left (phase_le W.hL hx) (by positivity : 0 ≤ 2*W.k^2)).trans W.k_phase
  exact (drift_bound (W.r_one ht ht0) (grad_one hx) W.hM ha hb v vx).trans
    (bulk_lower W.hh (W.r_one ht ht0) (grad_one hx) W.k_diff hp (W.lower_small ht ht0) v vx)

/-- The squared observed operator controls the cross term after conjugation. -/
theorem cross_bound {P Q e R w B : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hB : 2*e^2 ≤ B) (he : P + Q + e = w * R) :
    2*P*Q - B ≤ 2*R^2 := by
  have hr : (P+Q+e)^2 ≤ R^2 := by
    rw [he, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  nlinarith only [hr, hB, sq_nonneg (P-Q), sq_nonneg (P+Q+2*e)]

end BoundaryControl.Proof.Carleman
