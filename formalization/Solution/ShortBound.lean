module

public import Solution.NodePivot

/-! Short-time interpolation bound for given signed data on the true exponential family. -/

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
variable {e : ι → ℝ} {B : ℝ}

def budget (S : Finset ι) (e : ι → ℝ) (Ω T h : ℝ) :=
  6 * Real.exp ((T-spanTime S (radius Ω ∘ e) h)*Ω/(2*h))

theorem budget_pos (S : Finset ι) (e : ι → ℝ) (Ω T h : ℝ) : 0 < budget S e Ω T h := by
  unfold budget; positivity

namespace Multiplier
variable (A : Multiplier S (radius Ω ∘ e) b h T)

def source (t : ℝ) (Y : ℂ → ℂ) (i : ι) :=
  (charge S e Ω i:ℂ) * damp ((t-T)/h) (e i) * damp (T*Ω/(2*h)) (node Ω (e i)) *
    Y (e i) / (A.U (radius Ω (e i)) * smooth (e i)^2)

theorem match_exp (hΩ : 0 < Ω) (E h T t : ℝ) :
    damp (T/(2*h)) E * Complex.exp (↑(T/(2*h))*↑(radius Ω E)) *
      damp ((t-T)/h) E * damp (T*Ω/(2*h)) (node Ω E) = damp (t/h) E := by
  rw [damp,damp,damp,damp,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold node
  have := Complex.ofReal_ne_zero.mpr hΩ.ne'
  push_cast
  field_simp
  ring

end Multiplier

namespace Prepared
variable (M : Prepared S (radius Ω ∘ e) b h T d γ v)
  (A : Multiplier S (radius Ω ∘ e) b h T)

include M

theorem at_source (hv : v ≤ Ω) (hΩ : 0 < Ω) (he : ∀ i, 0 < e i) (hei : Function.Injective e)
    (hi : i ∈ S) (t : ℝ) (Y : ℂ → ℂ) :
    damp (T/(2*h)) (e i) * (A.transfer Ω (e i) * (A.source t Y i *
      den (S.erase i) e (e i))) * smooth (e i)^2 = damp (t/h) (e i)*Y (e i) := by
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (M.normU A hv i))
  have hs := smooth_ne (z := e i) (he i)
  rw [← Multiplier.match_exp hΩ (e i) h T t,Multiplier.source]
  have hc := value_charge A hΩ he hei hi
  calc
    _ = damp (T/(2*h)) (e i) * (A.transfer Ω (e i) * (↑(charge S e Ω i) *
      den (S.erase i) e (e i))) * damp ((t-T)/h) (e i) * damp (T*Ω/(2*h)) (node Ω (e i)) *
        Y (e i) / A.U (radius Ω (e i)) := by field_simp
    _ = _ := by rw [hc]; field_simp

theorem interpolation (hv : v ≤ Ω) (hΩ : 0 < Ω) (he : ∀ i, 0 < e i)
    (hei : Function.Injective e) (ht : T+2*h ≤ t)
    (Y : ℂ → ℂ) (hb : 0 ≤ B)
    (hx : ∀ z : ℂ, z.re = 0 → ‖fractions S e (A.source t Y) z‖ ≤ B) (x : ι → ℝ) :
    ‖∑ i ∈ S, (x i:ℂ)*(damp (t/h) (e i)*Y (e i))‖ ≤
      8*(budget S e Ω T h * B)*(Real.sqrt t*observed S e x h t/h) := by
  have hh := M.hh
  have ht' : 0 ≤ t := by linarith [M.hT]
  have hs : 2*(T/(2*h))+2 ≤ t/h := by field_simp; linarith
  exact (M.transfer A hΩ he).estimate (g := fun z => damp (t/h) z*Y z)
    (fun i _ => he i) (budget_pos _ _ _ _ _).le hb hx hh ht' hs x
    (fun _ hi => M.at_source A hv hΩ he hei hi t Y)

end Prepared

end BoundaryControl.Proof.Short
