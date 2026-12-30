module

public import Solution.TransferBounds

/-! Two rectangle identities for recovering a value of an entire transform from the observation interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}

open Complex

variable {R X C : ℝ} {f g : ℂ → ℂ}


def axis (R : ℝ) (f : ℂ → ℂ) := arc 0 I (-R) R f
def across (v X : ℝ) (f : ℂ → ℂ) := arc (I*v) 1 0 X f
def fence (X R : ℝ) (f : ℂ → ℂ) :=
  across R X f - across (-R) X f - arc X I (-R) R f

theorem rect (hE : 0 < E) (hR : 0 < R) (hf : Differentiable ℂ f)
    {σ : ℂ} (hx : ∀ t : ℝ, σ * (↑E-path X I t) ∈ slitPlane) :
    axis R (fun z => f z / (↑E-z)) + fence X R (fun z => f z / (↑E-z)) =
      f E * ((log (σ*(↑E-path X I R))-log (↑E-path X I R)) -
        (log (σ*(↑E-path X I (-R)))-log (↑E-path X I (-R)))) := by
  have hs : Differentiable ℂ (dslope f (↑E)) := fun w =>
    ((hf.analyticAt w).dslope _).differentiableAt
  obtain ⟨g,hg⟩ := hs.isExactOn_univ
  have hg' (z : ℂ) := hg z (mem_univ z)
  have ha := arc_formula (E := E) (a := -R) (b := R) (p := 0) (u := I) (σ := 1) hf hg'
    (fun t _ => by rw [one_mul,mem_slitPlane_iff]; left; simp [path,hE])
  have hb (v : ℝ) (hv : v ≠ 0) :=
    arc_formula (E := E) (a := 0) (b := X) (p := I*v) (u := 1) (σ := 1) hf hg'
      (fun t _ => by rw [one_mul,mem_slitPlane_iff]; right; simp [path,hv])
  have hc := arc_formula (E := E) (a := -R) (b := R) (p := X) (u := I) (σ := σ) hf hg'
    (fun t _ => hx t)
  have ht (v : ℝ) : path (I*v) 1 X = path X I v := by simp [path,add_comm]
  have h₀ (v : ℝ) : path (I*v) 1 0 = path 0 I v := by simp [path]
  rw [axis,fence,across,across,ha,hb _ hR.ne',hb _ (neg_ne_zero.mpr hR.ne'),hc]
  simp only [ht,h₀,one_mul]
  ring

theorem rect_right (hE : 0 < E) (hR : E < R) (hf : Differentiable ℂ f) :
    axis R (fun z => f z / (↑E-z)) + fence R R (fun z => f z / (↑E-z)) =
      residue * f E := by
  have hr := hE.trans hR
  rw [rect (X := R) (σ := -1) hE hr hf
    (fun t => by rw [mem_slitPlane_iff]; left; simp [path,hR])]
  have hl : (↑E-path R I R).im < 0 := by simp [path,hr]
  have hu : 0 < (↑E-path R I (-R)).im := by simp [path,hr]
  rw [neg_one_mul,neg_one_mul,jump_lower hl,jump_upper hu,residue]
  ring

theorem rect_left (hE : 0 < E) (hR : 0 < R) (hf : Differentiable ℂ f) :
    axis R (fun z => f z / (↑E-z)) + fence (-R) R (fun z => f z / (↑E-z)) = 0 := by
  have hx : -R < E := by linarith
  rw [rect (X := -R) (σ := 1) hE hR hf
    (fun t => by rw [mem_slitPlane_iff]; left; simp [path]; linarith)]
  simp

end BoundaryControl.Proof.Short
