module

public import Solution.Defect

/-! Real shifts of the finite product. Normalization at zero writes each shifted factor as a convex combination of the identity and a reflection. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine.Tilt

variable {ι κ : Type} {A : Finset ι} {r b : ι → ℝ} {S : Finset κ} {w : κ → ℝ}
variable {u v a d s t h : ℝ} {F G : ℝ → ℝ}


private theorem convex_sq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1) :
    ‖s • x + t • y‖^2 ≤ s * ‖x‖^2 + t * ‖y‖^2 := by
  have hc := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := X))).pow
    (fun x _ => norm_nonneg x) 2
  exact hc.2 (mem_univ x) (mem_univ y) hs ht he

theorem Contractive.mix (hf : Contractive F) (hg : Contractive G)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1) :
    Contractive (fun x => s*F x + t*G x) := by
  intro ι A r b hr v hv u hu
  have hx : synth A r (scaled r b (fun x => s*F x+t*G x)) =
      s • synth A r (scaled r b F) + t • synth A r (scaled r b G) := by
    simp only [synth,scaled,Finset.smul_sum,← Finset.sum_add_distrib,smul_smul,← add_smul]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  have hd : divided A r b (fun x => s*F x+t*G x) v =
      s * divided A r b F v + t * divided A r b G v := by
    simp only [divided,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₁ := convex_sq (synth A r (scaled r b F)) (synth A r (scaled r b G)) hs ht he
  have h₂ := convex_sq (u*F v) (u*G v) hs ht he
  simp only [smul_eq_mul,Real.norm_eq_abs,sq_abs] at h₂
  have h₃ := div_le_div_of_nonneg_right h₂ (show 0 ≤ 2*v by positivity)
  have h₄ := add_le_add (mul_le_mul_of_nonneg_left (hf A r b hr v hv u hu) hs)
    (mul_le_mul_of_nonneg_left (hg A r b hr v hv u hu) ht)
  rw [← add_mul,he,one_mul] at h₄
  rw [hx,hd]
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [h₁,h₃,h₄]

def tilt (a d s : ℝ) := factor a (s-d) / factor a (-d)
def shifted (S : Finset κ) (w : κ → ℝ) (d s : ℝ) :=
  product S w (s-d) / product S w (-d)

theorem Contractive.congr (hf : Contractive F) (he : ∀ x > 0, F x = G x) :
    Contractive G := by
  intro ι A r b hr v hv u hu
  have hx : synth A r (scaled r b F) = synth A r (scaled r b G) :=
    Finset.sum_congr rfl fun i hi => by rw [scaled,scaled,he _ (hr i hi)]
  have hd : divided A r b F v = divided A r b G v :=
    Finset.sum_congr rfl fun i hi => by rw [he _ (hr i hi),he _ hv]
  rw [← hx,← hd,← he _ hv]
  exact hf A r b hr v hv u hu

theorem tilt_contractive (hd : 0 ≤ d) (ha : d < a) :
    Contractive (tilt a d) := by
  have hp := hd.trans_lt ha
  have ht := sub_pos.mpr ha
  have he : d/(a+d) + a/(a+d) = 1 := by rw [← add_div,add_comm d,div_self (by positivity)]
  refine Contractive.congr (Contractive.mix identity (factor_contractive ht)
    (by positivity : 0 ≤ d/(a+d)) (by positivity : 0 ≤ a/(a+d)) he) ?_
  intro x hx
  unfold tilt factor
  rw [show a+(x-d) = a-d+x by ring,sub_neg_eq_add,← sub_eq_add_neg]
  field_simp
  ring

theorem shifted_contractive (S : Finset κ) (hd : 0 ≤ d) (hw : ∀ k ∈ S, d < w k) :
    Contractive (shifted S w d) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show shifted (∅ : Finset κ) w d = fun _ => 1 by funext s; simp [shifted,product]]
    exact identity
  | @insert i S hi ih =>
    have he : shifted (insert i S) w d = fun s => tilt (w i) d s * shifted S w d s := by
      funext s
      rw [tilt,shifted,shifted,product,product,product,product,Finset.prod_insert hi,
        Finset.prod_insert hi,div_mul_div_comm]
    rw [he]
    exact Contractive.mul (tilt_contractive hd (hw i (Finset.mem_insert_self _ _)))
      (ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)))

end BoundaryControl.Proof.HalfLine.Tilt
