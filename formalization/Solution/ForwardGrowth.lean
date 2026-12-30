module

public import Solution.Growing

/-! Exponential growth of the determinant on the negative axis, uniformly over bounded energies. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


namespace Band

variable (B : Band L a c 0)

def damping := B.K / κ L a 0
def upperRoot (R M : ℝ) := Real.sqrt (M^2+R+B.N)
def lowerFactor (R M : ℝ) := Real.exp (L*B.damping) * (1+2*B.upperRoot R M)

theorem damping_pos : 0 < B.damping := div_pos B.kpos B.κ_pos

theorem lowerFactor_pos (R M : ℝ) : 0 < B.lowerFactor R M := by
  unfold lowerFactor upperRoot
  positivity

theorem growth_control (hh : 0 < h) (he : 0 ≤ E) (hx : x ∈ Ioo 0 L) :
    ∃ r, HasDerivAt (root a E) r x ∧
      root a E x ^2 ≤ Q L a c h x - -E + h*(r + B.damping * root a E x) := by
  have hx' := Ioo_subset_Icc_self hx
  refine ⟨_,root_deriv B.ha (B.shifted he) hx,?_⟩
  have h₁ := B.derivative_bound he hx'
  have h₂ : B.K ≤ B.damping * root a E x := by
    simpa [damping,div_mul_cancel₀ _ B.κ_pos.ne'] using
      mul_le_mul_of_nonneg_left (B.κ_le he hx') B.damping_pos.le
  have hr : root a E x ^2 = V a x + E :=
    Real.sq_sqrt ((B.shifted he).le.trans (add_le_add_left (m_le B.ha.continuousOn hx') E))
  rw [hr,Q]
  have hk := (neg_le_abs (D L (V a) x / (2 * root a E x)))
  have hw := neg_le_abs (W L a c x)
  linarith only [mul_le_mul_of_nonneg_left ((add_le_add hk hw).trans (h₁.trans h₂)) hh.le]

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


include G in
theorem q_pos (he : 0 ≤ E) (x : ℝ) (hx : x ∈ Icc 0 L) :
    0 ≤ Q L a c h x - -E := by
  linarith [G.bound x hx,G.B.gap_pos]

theorem y_lower (he : 0 ≤ E) (hx : x ∈ Icc 0 L) :
    x/h ≤ G.H.y (-E) x :=
  (G.H.flow (-E)).linear_lower G.hh (G.H.y_zero _) (G.H.vel_zero _) (G.q_pos he) hx

theorem y_pos (he : 0 ≤ E) : 0 < G.H.y (-E) L :=
  (div_pos G.B.hL G.hh).trans_le (G.y_lower he (right_mem_Icc.mpr G.B.hL.le))

theorem det_negative (_he : 0 ≤ E) : G.H.det (-↑E) = ↑(G.H.y (-E) L) := by
  rw [G.H.y_eq (-E) (right_mem_Icc.mpr G.B.hL.le),Complex.ofReal_neg]
  rfl

theorem det_norm (he : 0 ≤ E) : ‖G.H.det (-↑E)‖ = G.H.y (-E) L := by
  rw [G.det_negative he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (G.y_pos he)]

theorem det_lower {M : ℝ} (hh : h ≤ 1) (hl : h ≤ L)
    (hb : ∀ x ∈ Icc 0 L, p a x ≤ M) (he : 0 ≤ E) (hr : E ≤ R) :
    Real.exp (A L a E/h) ≤ G.B.lowerFactor R M * G.H.y (-E) L := by
  have hx := right_mem_Icc.mpr G.B.hL.le
  have hu : 1 ≤ G.H.y (-E) L :=
    (one_le_div G.hh |>.mpr hl).trans (G.y_lower he hx)
  have hb' (t : ℝ) (ht : t ∈ Icc 0 L) : V a t + E ≤ M^2+R := by
    exact add_le_add (pow_le_pow_left₀ (p_nonneg _ t) (hb _ ht) 2) hr
  have hm := G.B.npos
  have hk : root a E L ≤ G.B.upperRoot R M :=
    Real.sqrt_le_sqrt ((hb' _ hx).trans (le_add_of_nonneg_right hm.le))
  have hq (t : ℝ) (ht : t ∈ Icc 0 L) :
      Q L a c h t - -E ≤ (G.B.upperRoot R M)^2 := by
    rw [Q,Band.upperRoot,Real.sq_sqrt (by have := he.trans hr; positivity)]
    have h₁ := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (G.B.W_bound _ ht)) G.hh.le
    linarith [hb' _ ht,mul_le_mul_of_nonneg_right hh hm.le]
  have s := G.H.flow (-E)
  have hv := s.cone G.hh (G.H.y_zero _) (G.H.vel_zero _) (G.q_pos he) G.B.hL
    (show 0 ≤ G.B.upperRoot R M from Real.sqrt_nonneg _) hq hx
  have hg := s.growing G.hh (G.H.y_zero _) (G.H.vel_zero _) (G.q_pos he) G.B.hL
    G.B.damping_pos.le (root_smooth G.B.ha (G.B.shifted he)).continuousOn
    (fun _ ht => G.B.growth_control G.hh he ht) hx
  rw [show (∫ t in (0:ℝ)..L, root a E t) = A L a E from (integral_dx G.B.hL.le).symm,
    Real.exp_sub] at hg
  rw [Band.lowerFactor,mul_assoc,← div_le_iff₀' (Real.exp_pos _)]
  exact hg.trans (by linarith [mul_le_mul_of_nonneg_right hk (G.y_pos he).le])

end Gapped

end BoundaryControl.Proof.Spectrum
