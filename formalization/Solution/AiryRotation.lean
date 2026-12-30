module

public import Solution.AiryContraction

/-! Rotation to the directions on which the cubic has negative real value. A single primitive works on all four sides. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Critical

open Spectrum HalfLine Short Contour
open scoped Classical

variable {L h d r t s y x v X T E A C R M K ε : ℝ} {a c : ℝ → ℝ} {z w : ℂ}
variable {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

open Complex
variable {u : ℂ} {g j : HalfLine.Space} {F G : ℝ → ℂ → ℂ}

namespace Rotate


def m₀ : ℝ := (Real.sqrt 3)⁻¹
def turn (u : ℂ) := (m₀:ℂ) + (u-1)
def sample (z : ℂ) := airy z / (1+z)
def connector (u : ℂ) (R : ℝ) := arc ((u-1)*R) 1 (m₀*R) (1+R) sample
def rotateLeg (u : ℂ) (R : ℝ) := arc 0 (turn u) 0 R sample

theorem m_bounds : 1/2 ≤ m₀ ∧ m₀ ≤ 1 ∧ 0 < m₀ := by
  have hs : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have ht : 1 ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
  unfold m₀
  exact ⟨by rw [one_div]; exact inv_anti₀ (by positivity) hs,inv_le_one_of_one_le₀ ht,by positivity⟩

theorem dir_re (hu : Direction u) : u.re = 1 := by rcases hu with rfl|rfl <;> simp
theorem dir_im (hu : Direction u) : u.im^2 = 1 := by rcases hu with rfl|rfl <;> simp

theorem turn_re (hu : Direction u) : (turn u).re = m₀ := by simp [turn,dir_re hu]
theorem turn_im (u : ℂ) : (turn u).im = u.im := by simp [turn]

theorem length (hR : 0 ≤ R) : m₀*R ≤ 1+R :=
  (mul_le_of_le_one_left hR m_bounds.2.1).trans (le_add_of_nonneg_left zero_le_one)

theorem sample_primitive :
    ∃ b : ℂ → ℂ, ∀ (p u : ℂ) (r s : ℝ),
      (∀ t ∈ uIcc r s, 0 ≤ (path p u t).re) →
      arc p u r s sample = b (path p u s) - b (path p u r) := by
  let f := fun z => -airy z
  have hf : Differentiable ℂ f := by unfold f airy; fun_prop
  have hs : Differentiable ℂ (dslope f (↑(-1:ℝ))) := fun w =>
    ((hf.analyticAt w).dslope _).differentiableAt
  obtain ⟨g,hg⟩ := hs.isExactOn_univ
  have he : sample = fun z => f z/(↑(-1:ℝ)-z) := by
    ext1 z
    rw [sample,show (↑(-1:ℝ):ℂ)-z = -(1+z) by push_cast; ring]
    exact (neg_div_neg_eq _ _).symm
  refine ⟨fun z => -g z-f (↑(-1:ℝ))*log (-1*(↑(-1:ℝ)-z)),fun p u r s hp => ?_⟩
  rw [he]
  apply arc_formula hf (fun z => hg z (mem_univ z))
  intro t ht
  rw [mem_slitPlane_iff,neg_one_mul,neg_sub]
  left
  rw [sub_re,ofReal_re]
  linarith [hp _ ht]

theorem rotate (hu : Direction u) (hR : 0 ≤ R) :
    arc 1 u 0 R sample - connector u R = rotateLeg u R - arc 0 1 0 1 sample := by
  obtain ⟨b,hb⟩ := sample_primitive
  have hg (u p : ℂ) (s : ℝ) (h₁ : 0 ≤ p.re) (h₂ : 0 ≤ u.re) (hs : 0 ≤ s) :
      arc p u 0 s sample = b (path p u s) - b p := by
    rw [hb,show path p u 0 = p by simp [path]]
    intro t ht
    rw [uIcc_of_le hs] at ht
    rw [path,add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact add_nonneg h₁ (mul_nonneg h₂ ht.1)
  rw [connector,rotateLeg,hg _ _ _ (by simp) (by rw [dir_re hu]; norm_num) hR,
    hg _ _ _ (by simp) (by rw [turn_re hu]; exact m_bounds.2.2.le) hR,
    hg _ _ _ (by simp) (by simp) zero_le_one,hb]
  · have h₁ : path ((u-1)*R) 1 (1+R) = path 1 u R := by simp [path]; ring
    have h₂ : path ((u-1)*R) 1 (m₀*R) = path 0 (turn u) R := by simp [path,turn]; ring
    rw [h₁,h₂,show path 0 1 1 = 1 by simp [path]]
    ring
  intro t ht
  rw [uIcc_of_le (length hR)] at ht
  simpa [path,dir_re hu] using (mul_nonneg m_bounds.2.2.le hR).trans ht.1

end Rotate

end BoundaryControl.Proof.Critical
