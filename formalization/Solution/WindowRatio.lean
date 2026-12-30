module

public import Solution.ModeBounds
public import Solution.RightSign

/-! Exact window multipliers relative to the signed characteristic residue. -/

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


variable (G : Gapped L a c h)

def residue (i : Level L a c h) := -G.H.y (-i.energy) L * i.flux * i.rightFlux

def ratio (S : Finset (Level L a c h)) (i : Level L a c h) :=
  Spectrum.multiplier S i / residue G i

theorem residue_ne (i : Level L a c h) : residue G i ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (G.y_pos (G.positive i).le).ne') (i.flux_ne G.H))
    (G.right_ne i)

theorem ratio_le (S : Finset (Level L a c h)) (i : Level L a c h) : |ratio G S i| ≤ 1 := by
  rw [ratio,abs_div,div_le_iff₀ (abs_pos.mpr (residue_ne G i)),one_mul,residue,
    abs_mul,abs_mul,abs_neg,abs_of_pos (G.y_pos (G.positive i).le),← G.det_norm (G.positive i).le]
  exact G.abs_multiplier_le S i

theorem ratio_limit (i : Level L a c h) :
    Tendsto (fun R => ratio G (G.window R) i) atTop (𝓝 1) := by
  have ht : Tendsto (fun R => Spectrum.multiplier (G.window R) i) atTop (𝓝 (residue G i)) :=
    G.multiplier_real i
  simpa only [ratio,div_self (residue_ne G i)] using ht.div_const (residue G i)

theorem inside_eq (hr : V a L+1 < R) :
    inside (G.window R) = inside (G.window (V a L+2)) := by
  ext i
  simp only [inside,Finset.mem_filter,G.mem_window]
  exact ⟨fun h => ⟨h.2.2.trans_lt (by linarith),h.2⟩,fun h => ⟨h.2.2.trans_lt hr,h.2⟩⟩

variable (B : Band L a c 0)

def summand (S : Finset (Level L a c h)) (i : Level L a c h) :=
  ratio G S i • (Endpoint.weighted i • actual B ⟨h,i⟩)

def op (S : Finset (Level L a c h)) : Operator := ∑ i ∈ S, summand G B S i

theorem inner_diff :
    Tendsto (fun R => (∑ i ∈ inside (G.window R), summand G B (G.window R) i) -
      movingVector (actual B) (G.window R)) atTop (𝓝 0) := by
  let S := inside (G.window (V a L+2))
  have hi (i : Level L a c h) (_ : i ∈ S) :
      Tendsto (fun R => summand G B (G.window R) i) atTop
        (𝓝 (Endpoint.weighted i • actual B ⟨h,i⟩)) := by
    simpa only [summand,one_smul] using (ratio_limit G i).smul
      (tendsto_const_nhds (x := Endpoint.weighted i • actual B ⟨h,i⟩))
  have ht := (tendsto_finsetSum S hi).sub_const (movingVector (actual B) (G.window (V a L+2)))
  simp only [movingVector,S,sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (V a L+1)] with R hr
  simp only [movingVector,inside_eq G hr]

end BoundaryControl.Proof.Endpoint.Response
