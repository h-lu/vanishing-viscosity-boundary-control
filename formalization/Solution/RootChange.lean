module

public import Solution.SlowTransfer

/-! Exact first variation of the forbidden action, preserving the subprincipal coefficient. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Amplitude

open Spectrum Turning Short Edge Distribution
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}


def rootH (L h : ℝ) (a c : ℝ → ℝ) (E x : ℝ) := Real.sqrt (potential L h a c E x)
def quarter (L h : ℝ) (a c : ℝ → ℝ) (E x : ℝ) := Real.sqrt (rootH L h a c E x)
def changeRate (L h : ℝ) (a c : ℝ → ℝ) (E x : ℝ) :=
  W L a c x/(rootH L h a c E x+root a E x)
def correction (L h : ℝ) (a c : ℝ → ℝ) (E : ℝ) :=
  ∫ x, changeRate L h a c E x ∂dx L

theorem rootH_zero (L : ℝ) (a c : ℝ → ℝ) (E x : ℝ) : rootH L 0 a c E x = root a E x := by
  simp [rootH,potential,root,Q]

theorem rootH_tendsto (L : ℝ) (a c : ℝ → ℝ) (x : ℝ)
    (ha : Tendsto α l₀ (𝓝 0)) (hb : Tendsto β l₀ (𝓝 E)) :
    Tendsto (fun i => rootH L (α i) a c (β i) x) l₀ (𝓝 (root a E x)) := by
  have ht := (((ha.mul_const (W L a c x)).const_add (V a x)).sub hb.neg).sqrt
  simpa only [zero_mul,add_zero,sub_neg_eq_add,rootH,potential,Q,root] using! ht


variable (B : Band L a c 0)
include B


theorem quarter_pos (he : 0 ≤ E) (hx : x ∈ Icc 0 L) : 0 < quarter L 0 a c E x := by
  rw [quarter,rootH_zero]
  exact Real.sqrt_pos_of_pos (root_pos B.ha.continuousOn (B.shifted he) hx)

theorem change_cont (h : ℝ) (he : 0 ≤ E) :
    ContinuousOn (changeRate L h a c E) (Icc 0 L) :=
  (W_cont B.hL B.ha B.hc.continuousOn).div
    (((q_smooth B h).continuousOn.sub continuousOn_const).sqrt.add
      (root_smooth B.ha (B.shifted he)).continuousOn)
    fun _ hx => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (root_pos B.ha.continuousOn (B.shifted he) hx)).ne'

theorem correction_eq (he : 0 ≤ E) (hh : 0 < h)
    (hp : ∀ x ∈ Icc 0 L, 0 ≤ potential L h a c E x) :
    correction L h a c E =
    ((∫ x, Real.sqrt (potential L h a c E x) ∂dx L)-BoundaryControl.A L a E)/h := by
  have h₁ : Integrable (fun x => Real.sqrt (potential L h a c E x)) (dx L) :=
    integrable_dx ((q_smooth B h).continuousOn.sub continuousOn_const).sqrt
  have h₂ : Integrable (fun x => Real.sqrt (V a x+E)) (dx L) :=
    integrable_dx ((cont_V B.ha.continuousOn).add continuousOn_const).sqrt
  rw [correction,BoundaryControl.A,← integral_sub h₁ h₂,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_Icc L] with x hx
  have ht := root_pos B.ha.continuousOn (B.shifted he) hx
  have hs := (B.shifted he).trans_le (add_le_add_left (m_le B.ha.continuousOn hx) E)
  unfold root at ht
  unfold changeRate rootH root
  rw [div_eq_div_iff (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ht).ne' hh.ne',
    mul_comm (_ - _) (_ + _),← sq_sub_sq,Real.sq_sqrt (hp _ hx),Real.sq_sqrt hs.le]
  unfold potential Q
  ring

end BoundaryControl.Proof.Endpoint.Amplitude
