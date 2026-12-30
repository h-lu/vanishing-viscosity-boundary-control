module

public import Solution.UnitPacket

/-! Cancellation of both flux factors, the determinant and the gauge at the negative critical time. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Response

open Spectrum Turning Short Edge Distribution HalfLine Rescale InnerProductSpace
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}

variable {j : Level L a c h} {z₀ z₁ : HalfLine.Space}
variable {b₀ : Level L a c h → ℝ} {u₀ : Modes L a c h}


variable (G : Gapped L a c h) (B : Band L a c 0)

def scalar (S : Finset (Level L a c h)) (z : HalfLine.Space) (i : Level L a c h) :=
  ratio G S i * Endpoint.weighted i * Amplitude.value B h i.energy *
    inner ℝ (kernel i.energy) z

theorem summand_eq (S : Finset (Level L a c h)) (z : HalfLine.Space) (i : Level L a c h) :
    summand G B S i z = scalar G B S z i • column i := by
  simp only [summand,actual,smul_apply,rankOne_apply,scalar,mul_smul]

theorem scalar_reduce (S : Finset (Level L a c h)) (z : HalfLine.Space) (i : Level L a c h) :
    scalar G B S z i =
      -(coefficient S z i / i.flux) * i.rightFlux *
        (Real.exp (adjusted L a i.energy/h) * Amplitude.cancel L h a i.energy) := by
  have hy := (G.y_pos (G.positive i).le).ne'
  have hf := i.flux_ne G.H
  have hr := G.right_ne i
  rw [scalar,ratio,residue,Endpoint.weighted,Endpoint.charge,Amplitude.value,dite_eq_left G.hh,
    show (B.medium G.hh).y (-i.energy) L = G.H.y (-i.energy) L from rfl,coefficient]
  field_simp

include G B in
theorem phase_identity (hn : Negative L a) (ht : t ∈ Ioo 0 (L/h)) (E : ℝ) :
    Real.exp (adjusted L a E/h) * Amplitude.cancel L h a E * Rescale.loss L h a t =
      Real.exp (-E*starTime L a/h) * gauge a h (L-h*t) := by
  have h₁ := rev_in (Amplitude.scale_in G.hh ht)
  have h₂ := reflected_P B.ha.continuousOn (Ioo_subset_Icc_self h₁)
  rw [sub_sub_cancel] at h₂
  rw [adjusted,Amplitude.cancel,Rescale.loss,h₂,gauge,F_negative hn (Ioo_subset_Icc_self h₁),
    ← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem column_identity (hn : Negative L a) (ht : t ∈ Ioo 0 (L/h))
    (S : Finset (Level L a c h)) (z : HalfLine.Space) (i : Level L a c h) :
    scalar G B S z i * full i t =
      coefficient S z i / i.flux * Real.exp (-i.energy*starTime L a/h) *
        (gauge a h (L-h*t) * i.φ (L-h*t)) := by
  rw [scalar_reduce,full,indicator_of_mem ht,scaled,back,← mul_assoc, mul_assoc
    (-(coefficient S z i / i.flux) * i.rightFlux),phase_identity G B hn ht]
  have hr := G.right_ne i
  field_simp

end BoundaryControl.Proof.Endpoint.Response
