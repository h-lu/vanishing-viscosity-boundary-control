module

public import Solution.Slit

/-! The shifted pivot identity at a pole and the nonzero denominators of the interpolation coefficients. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


open scoped Classical
variable {e : ι → ℝ}

def charge (S : Finset ι) (e : ι → ℝ) (Ω : ℝ) (i : ι) :=
  2*radius Ω (e i) / pivot S (node Ω ∘ e) i

theorem pivot_den (hΩ : 0 < Ω) (he : ∀ j, 0 < e j) (hi : i ∈ S) :
    (pivot S (node Ω ∘ e) i : ℂ) * den S (radius Ω ∘ e) (-↑(radius Ω (e i))) =
      (2:ℂ) * ↑(radius Ω (e i)) * den (S.erase i) e (e i) := by
  have hk : ∀ j, 0 < radius Ω (e j) := fun j => hΩ.trans (shift_lt_radius (he j) Ω)
  rw [pivot,product,Complex.ofReal_prod,den_erase hi,Function.comp_apply,Function.comp_apply,sub_neg_eq_add,
    ← two_mul,mul_left_comm,den,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [Function.comp_apply,real_factor hΩ (he j) (he i),sub_neg_eq_add,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add]
  exact div_mul_cancel₀ _ (by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (hk j) (hk i)).ne')

theorem charge_den (hΩ : 0 < Ω) (he : ∀ j, 0 < e j) (hei : Function.Injective e)
    (hi : i ∈ S) :
    (charge S e Ω i:ℂ) * den (S.erase i) e (e i) =
      den S (radius Ω ∘ e) (-↑(radius Ω (e i))) := by
  have hp := pivot_ne S (fun j => node_pos hΩ (he j)) (node_injective hΩ he hei) i
  have hp' : (pivot S (node Ω ∘ e) i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  rw [charge,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,div_mul_eq_mul_div,
    div_eq_iff hp',mul_comm (den S _ _)]
  exact (pivot_den hΩ he hi).symm

namespace Prepared

variable (M : Prepared S (radius Ω ∘ e) b h T d γ v)
  (A : Multiplier S (radius Ω ∘ e) b h T)

theorem value_charge (hΩ : 0 < Ω) (he : ∀ j, 0 < e j) (hei : Function.Injective e)
    (hi : i ∈ S) :
    A.transfer Ω (e i) * (↑(charge S e Ω i) * den (S.erase i) e (e i)) =
      Complex.exp (↑(T/(2*h))*↑(radius Ω (e i))) * A.U (radius Ω (e i)) := by
  rw [charge_den hΩ he hei hi]
  exact A.transfer_formula (by rw [← Complex.ofReal_pow,radius_sq]; push_cast; rfl)

include M in
theorem normU (hv : v ≤ Ω) (i : ι) : 1/2 ≤ ‖A.U (radius Ω (e i))‖ := by
  apply M.lower
  rw [Complex.ofReal_re]
  exact hv.trans (shift_le_radius _ _)

end Prepared

end BoundaryControl.Proof.Short
