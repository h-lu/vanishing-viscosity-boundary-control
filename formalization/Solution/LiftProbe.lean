module

public import Solution.PoleOde

/-! Separating a positive resolvent pole below the spectrum, with absolute errors independent of the family size. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


variable {r q : ℝ}

def premium (Ω q : ℝ) := (q+1)^2 * (Ω*(q^2+1)/(2*q^2))
def defect (q : ℝ) := (q+1)^2*(1+q⁻¹)+(q+2)

theorem premium_pos (hΩ : 0 < Ω) (hq : 0 < q) : 0 < premium Ω q := by
  unfold premium; positivity

theorem node_lt (hΩ : 0 < Ω) (hr : 0 < r) (he : r < E) : node Ω r < node Ω E :=
  div_lt_div_of_pos_right (add_lt_add he (radius_lt hr he _)) hΩ

theorem from_node (hΩ : 0 < Ω) (he : 0 < E) :
    Ω/2*(node Ω E-(node Ω E)⁻¹) = E := by
  rw [node_inv hΩ he,node]
  field_simp
  ring

theorem split_energy (hΩ : 0 < Ω) (hr : 0 < r) (he : r < E) (x : ℝ)
    (hq : q = node Ω r) (hv : v = node Ω E) :
    Ω*(q^2+1)/(2*q^2) * (x/(E-r)) =
      x/(v-q)+q⁻¹^2*(x/(v- -q⁻¹)) := by
  have hp := hq.symm ▸ node_pos hΩ hr
  have hu := hv.symm ▸ node_pos hΩ (hr.trans he)
  have hn : q < v := by rw [hq,hv]; exact node_lt hΩ hr he
  have hs : 0 < v- -q⁻¹ := by rw [sub_neg_eq_add]; positivity
  have hl := sub_pos.mpr hn
  have hx : E-r = Ω/2*((v-q)*(v- -q⁻¹)/v) := by
    rw [← from_node hΩ (hr.trans he),← from_node hΩ hr,← hq,← hv]
    field_simp
    ring
  rw [hx,sub_neg_eq_add,show v+q⁻¹ = (v*q+1)/q by field_simp]
  field_simp
  ring

theorem dual_terminal (S : Finset ι) (w : ι → ℝ) (hΩ : 0 < Ω) (he : 0 < w i)
    (h T : ℝ) :
    dual S w Ω h T i * Real.exp (-w i*T/h) =
      pulse S (node Ω ∘ w) (Ω*T/(2*h)) i := by
  rw [dual,pulse,div_mul_eq_mul_div,mul_assoc,← Real.exp_add]
  have hx : -(node Ω (w i))⁻¹*(Ω*T/(2*h)) + -w i*T/h =
      -node Ω (w i)*(Ω*T/(2*h)) := by
    rw [node_inv hΩ he,node]
    have := hΩ.ne'
    by_cases h' : h = 0
    · simp [h']
    field_simp
    ring
  rw [hx]
  rfl

def liftProbe (S : Finset ι) (w : ι → ℝ) (Ω h T r : ℝ) :=
  ∑ i ∈ S, dual S w Ω h T i * Real.exp (-w i*T/h) / (w i-r)

theorem lift_probe_lower (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hΩ : 0 < Ω) (hh : 0 < h) (ht : 0 ≤ T) (hr : 0 < r) (hg : ∀ i ∈ S, r < w i) :
    Real.exp (-node Ω r*(Ω*T/(2*h))) * inverse S (node Ω ∘ w) (node Ω r) ≤
      premium Ω (node Ω r) * liftProbe S w Ω h T r + defect (node Ω r) := by
  let t := Ω*T/(2*h)
  let q := node Ω r
  let x := node Ω ∘ w
  have ht' : 0 ≤ t := by unfold t; positivity
  have hq := node_pos hΩ hr
  have hj := node_injective hΩ hw hwi
  have hp := shaped_positive (fun i => node_gt hΩ (hw i)) hj (node_gt hΩ hr)
    (fun i hi => node_lt hΩ hr (hg i hi)) ht'
  have hn := shaped_negative S (fun i => node_pos hΩ (hw i)) hj hq ht'
  have he : Ω*(q^2+1)/(2*q^2)*liftProbe S w Ω h T r =
      shaped S x q t + q⁻¹^2 * shaped S x (-q⁻¹) t := by
    rw [shaped,shaped,liftProbe,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dual_terminal S w hΩ (hw i)]
    exact split_energy hΩ hr (hg i hi) _ rfl rfl
  have hl : -q⁻¹ ≤ q⁻¹^2 * shaped S x (-q⁻¹) t := by
    calc
      _ = q⁻¹^2 * (-q) := by have : 0 < q := hq; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  unfold premium defect
  rw [mul_assoc ((node Ω r+1)^2),he]
  have hv := mul_le_mul_of_nonneg_left hl (sq_nonneg (q+1))
  change Real.exp (-q*t)*inverse S x q ≤ (q+1)^2 * shaped S x q t + (q+1)^2 + (q+2) at hp
  change Real.exp (-q*t)*inverse S x q ≤ (q+1)^2 * _ + ((q+1)^2*(1+q⁻¹)+(q+2))
  linarith only [hp,hv]

end BoundaryControl.Proof.Short
