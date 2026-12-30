module

public import Solution.Numerator

/-! Division at the actual simple poles and construction of an even entire multiplier. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


variable {f : ℂ → ℂ}

theorem strip_den (hwi : Function.Injective w) (hf : Differentiable ℂ f)
    (hz : ∀ i ∈ S, f (w i) = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = den S w z * g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f,hf,by simp [den]⟩
  | @insert i S hi ih =>
    let u := fun z => -dslope f (↑(w i)) z
    have hu : Differentiable ℂ u := fun z => ((hf.analyticAt z).dslope _).differentiableAt.neg
    have he (z : ℂ) : ((w i:ℂ)-z) * u z = f z := by
      rw [show (w i:ℂ)-z = -(z-↑(w i)) by ring,show u z = -_ from rfl,neg_mul_neg]
      exact (sub_smul_dslope f _ _).trans (by rw [hz i (Finset.mem_insert_self _ _),sub_zero])
    have hn (j : ι) (hj : j ∈ S) : u (w j) = 0 := by
      have hv : (w i:ℂ) ≠ ↑(w j) := by
        rw [ne_eq,Complex.ofReal_inj]
        exact fun he => hi (hwi he ▸ hj)
      exact (mul_eq_zero.mp ((he _).trans (hz j (Finset.mem_insert_of_mem hj)))).resolve_left
        (sub_ne_zero.mpr hv)
    obtain ⟨g,hg,hg'⟩ := ih hu hn
    exact ⟨g,hg,fun z => by rw [← he,hg',den,den,Finset.prod_insert hi,mul_assoc]⟩

theorem strip_pair (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hf : Differentiable ℂ f) (hz : ∀ i ∈ S, f (w i) = 0)
    (he : ∀ z, f (-z) = f z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, g (-z) = g z) ∧
      ∀ z, f z = den S w z * den S w (-z) * g z := by
  obtain ⟨u,hu,hu'⟩ := strip_den hwi hf hz
  have hn (i : ι) (hi : i ∈ S) : u (-↑(w i)) = 0 := by
    have hv := den_ne (S := S) (w := w) (z := -↑(w i)) (fun j _ => by
      rw [ne_eq,← Complex.ofReal_neg,Complex.ofReal_inj]
      linarith [hw i,hw j])
    exact (mul_eq_zero.mp ((hu' _).symm.trans ((he _).trans (hz i hi)))).resolve_left hv
  obtain ⟨v,hv,hv'⟩ := strip_den hwi (f := fun z => u (-z)) (by fun_prop) hn
  have h₁ (z : ℂ) : f (-z) = den S w (-z) * (den S w z * v z) :=
    (hu' _).trans (congrArg (den S w (-z) * ·) (hv' z))
  refine ⟨fun z => (v z + v (-z))/2,by fun_prop,fun z => by dsimp; rw [neg_neg,add_comm],?_⟩
  intro z
  have h₂ := h₁ z
  have h₃ := h₁ (-z)
  rw [he] at h₂
  rw [neg_neg] at h₃
  linear_combination h₂/2 + h₃/2

structure Multiplier (S : Finset ι) (w b : ι → ℝ) (h T : ℝ) where
  m : ℂ → ℂ
  entire : Differentiable ℂ m
  even : ∀ z, m (-z) = m z
  identity : ∀ z, symmetric S w b h T z = den S w z * den S w (-z) * m z

theorem Clearance.multiplier (M : Clearance S w h T d γ) (hf : lateFactor h d γ ≤ 1/2) :
    ∃ b : ι → ℝ, ‖packet S w h b‖ ≤ 2 * lateFactor h d γ ∧ Nonempty (Multiplier S w b h T) := by
  obtain ⟨b,hb,hb'⟩ := M.solve hf
  obtain ⟨g,hg,he,hi⟩ := strip_pair M.pos M.inj (symmetric_entire S w b h T)
    (fun i hi => symmetric_zero M.pos M.inj M.hh hi (hb i hi)) (symmetric_even S w b h T)
  exact ⟨b,hb',⟨g,hg,he,hi⟩⟩

end BoundaryControl.Proof.Short
