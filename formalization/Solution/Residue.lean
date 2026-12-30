module

public import Solution.ShortAction

/-! Separating the exponential part of a slit-plane residue from the signed derivative of the Dirichlet determinant. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


open Spectrum.Determinant

def residue (S : Finset (Level L a c h)) (i : Level L a c h) :=
  i.energy / ∏ j ∈ S.erase i, ((j.energy-i.energy)/j.energy)

variable (G : Gapped L a c h)

include G

theorem gross_exp (S : Finset (Level L a c h)) (Ω : ℝ) (hr : 0 ≤ r) :
    Real.exp (gross S Ω r / h) = ∏ j ∈ S, (radius Ω j.energy+r)/j.energy := by
  rw [gross,mul_div_cancel_left₀ _ G.hh.ne',Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ => Real.exp_log
    (div_pos (add_pos_of_pos_of_nonneg ((G.positive j).trans_le (le_radius _ _)) hr)
      (G.positive j))

theorem charge_residue (hi : i ∈ S) (hΩ : 0 < Ω) :
    charge S Level.energy Ω i =
      residue S i * Real.exp (gross S Ω (radius Ω i.energy)/h) := by
  have he := G.positive i
  have hp : (∏ j ∈ S.erase i, j.energy) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => (G.positive j).ne')
  rw [gross_exp G S Ω (radius_nonneg _ _),← Finset.mul_prod_erase S _ hi,
    ← two_mul,charge,pivot,product,residue]
  simp only [Function.comp_apply,real_factor hΩ (G.positive _) (G.positive i),
    Finset.prod_div_distrib]
  field_simp

theorem residue_poly (S : Finset (Level L a c h)) (i : Level L a c h) :
    (residue S i:ℂ) = (i.energy:ℂ)/poly (S.erase i) i.energy := by
  rw [residue, Complex.ofReal_div,Complex.ofReal_prod,poly]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [atom_eq (G.positive j)]; push_cast; rfl

theorem residue_limit (i : Level L a c h) :
    Tendsto (fun R => residue (G.window R) i) atTop
      (𝓝 (-h * G.H.y 0 L * i.flux * i.rightFlux)) := by
  have hd : deriv G.H.det i.energy ≠ 0 := by
    intro hn
    have he := G.H.residue_eq i
    simp [hn] at he
  have hn := G.det_ne (z := 0) le_rfl
  have he := Complex.ofReal_ne_zero.mpr (G.positive i).ne'
  have ht := (tendsto_const_nhds (x := (i.energy:ℂ))).div (G.erased_limit i)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr he) hd) hn)
  have hf : G.H.det 0 = ↑(G.H.y 0 L) := by simpa using G.det_negative (le_refl (0:ℝ))
  have hq : (i.energy:ℂ) / (-↑i.energy * deriv G.H.det i.energy / G.H.det 0) =
      ((-h * G.H.y 0 L * i.flux * i.rightFlux:ℝ):ℂ) := by
    push_cast
    rw [← hf]
    field_simp
    linear_combination G.H.residue_eq i
  rw [hq] at ht
  have hx := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,Complex.ofReal_re] at hx
  exact hx.congr (fun R => by rw [Pi.div_apply,← residue_poly G,Complex.ofReal_re])


theorem residue_rel (hi : i ∈ G.window R) (hs : R ≤ s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      residue (G.window R) i = t*residue (G.window s) i := by
  let f := fun j : Level L a c h => (j.energy-i.energy)/j.energy
  have hu : (G.window R).erase i ⊆ (G.window s).erase i :=
    Finset.erase_subset_erase i fun _ hj => G.mem_window.mpr ((G.mem_window.mp hj).trans_le hs)
  let U := (G.window s).erase i \ (G.window R).erase i
  have hU (j) (hj : j ∈ U) : 0 < f j ∧ f j ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
    have hne := (Finset.mem_erase.mp h₁).1
    have hl : R ≤ j.energy := le_of_not_gt fun h =>
      h₂ (Finset.mem_erase.mpr ⟨hne,G.mem_window.mpr h⟩)
    exact ⟨div_pos (sub_pos.mpr ((G.mem_window.mp hi).trans_le hl)) (G.positive j),
      (div_le_one (G.positive j)).mpr (sub_le_self _ (G.positive i).le)⟩
  have hp := Finset.prod_pos (s := U) (f := f) fun j hj => (hU j hj).1
  refine ⟨∏ j ∈ U, f j,hp,Finset.prod_le_one₀ (fun j hj => (hU j hj).1.le)
    (fun j hj => (hU j hj).2),?_⟩
  unfold residue
  rw [← Finset.prod_sdiff (f := f) hu]
  change _ = (∏ j ∈ U, f j) * (i.energy / ((∏ j ∈ U, f j) * _))
  rw [← mul_div_assoc,mul_div_mul_left _ _ hp.ne']

theorem residue_bound (hi : i ∈ G.window R) :
    |residue (G.window R) i| ≤ h * G.H.y 0 L * |i.flux| * |i.rightFlux| := by
  have ht := (residue_limit G i).abs
  have hp : 0 < G.H.y 0 L := by simpa using G.y_pos (le_refl (0:ℝ))
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos G.hh,abs_of_pos hp] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop R] with s hs
  obtain ⟨t,hp,ht,he⟩ := residue_rel G hi hs
  rw [he,abs_mul,abs_of_pos hp]
  exact mul_le_of_le_one_left (abs_nonneg _) ht

theorem residue_sign (hi : i ∈ G.window R) :
    0 < residue (G.window R) i / i.flux * (-i.rightFlux) := by
  have ht := ((residue_limit G i).div_const i.flux).mul_const (-i.rightFlux)
  have hp : 0 < G.H.y 0 L := by simpa using G.y_pos (le_refl (0:ℝ))
  have hf := i.flux_ne G.H
  have he : -h * G.H.y 0 L * i.flux * i.rightFlux / i.flux * -i.rightFlux =
      h*G.H.y 0 L*i.rightFlux^2 := by field_simp
  rw [he] at ht
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop R).and
    (ht.eventually_const_lt (mul_pos (mul_pos G.hh hp) (sq_pos_of_ne_zero (G.right_ne i))))).exists
  obtain ⟨t,hp,_,he⟩ := residue_rel G hi hs
  rw [he,mul_div_assoc,mul_assoc]
  exact mul_pos hp hs'

end BoundaryControl.Proof.Short
