module

public import Solution.ShortLower

/-! From signed interpolation on cofinal windows to pointwise bounds for every finite packet. -/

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

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {σ K : ℝ} {z : ℂ}
open Contour


def bare (u : Modes L a c h) (t x : ℝ) :=
  ∑ j, Real.exp (-u.E j*t/h) * u.φ j x

def pointBound (L : ℝ) (a c : ℝ → ℝ) (h T x C : ℝ) : Prop :=
  ∀ u : Modes L a c h, |bare u T x| ≤ C * Real.sqrt (∫ t, u.out t ^ 2 ∂dx T)

theorem bare_eq (g : Groups u₁ S w) (H : Medium L a c h) (hx : x ∈ Icc 0 L) (T : ℝ) :
    (bare u₁ T x:ℂ) =
      ∑ i ∈ S, (w i:ℂ)*(damp (T/h) i.energy * H.Y i.energy x) := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-F a x/h)))
  rw [← Complex.ofReal_mul]
  exact g.state_eq H T hx

theorem extend_groups (hL : 0 < L) (u : Modes L a c h) :
    ∀ᶠ S : Finset (Level L a c h) in atTop, ∃ w, Groups u S w := by
  obtain ⟨S,w,g⟩ := groups_exist hL u
  filter_upwards [eventually_ge_atTop S] with U hU
  refine ⟨fun i => if i ∈ S then w i else 0,fun f => ?_⟩
  rw [g f]
  refine Eq.trans ?_ (Finset.sum_subset hU ?_)
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · exact fun i _ hi => by simp [hi]

def sumAt (A : SetUp S T Ω σ) (x : ℝ) (z : ℂ) :=
  fractions S Level.energy (A.A.source T (fun z => A.G.H.Y z x)) z

theorem point_interpolate (G : Gapped L a c h) (hx : x ∈ Icc 0 L) (hK : 0 ≤ K)
    (hb : ∀ᶠ R : ℝ in atTop, ∃ A : SetUp (G.window R) T Ω σ,
      budget (G.window R) Level.energy Ω σ h ≤ M ∧
      ∀ z : ℂ, z.re = 0 → ‖sumAt A x z‖ ≤ K) :
    pointBound L a c h T x (8*(M*K)*(Real.sqrt T/h)) := by
  intro u
  obtain ⟨R,⟨A,hb,ha⟩,w,g⟩ := (hb.and (G.cofinal.eventually (extend_groups G.B.hL u))).exists
  have hv : A.v ≤ Ω := by linarith [A.gap,A.hΩ]
  have hs := A.M.interpolation A.A hv A.hΩ G.positive (energy_injective _ _ _ _)
    A.duration (fun z => G.H.Y z x) hK ha w
  rw [← bare_eq g G.H hx T,Complex.norm_real,Real.norm_eq_abs,observed,← g.signal_eq] at hs
  refine hs.trans ?_
  have := G.hh
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hK)
      (show (0:ℝ) ≤ 8 by norm_num)) (by positivity)).trans_eq (by ring)


theorem point_mono (hp : pointBound L a c h T x C) (hc : C ≤ K) :
    pointBound L a c h T x K :=
  fun u => (hp u).trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

theorem point_ready (G : Gapped L a c h) (hx : x ∈ Icc 0 L) (hK : 0 ≤ K)
    (hg : 48*K*Real.sqrt T * Real.exp ((s+t)/h) ≤ h * Real.exp (r/h))
    (hb : ∀ᶠ R : ℝ in atTop, ∃ A : SetUp (G.window R) T Ω σ,
      budget (G.window R) Level.energy Ω σ h ≤ 6*Real.exp (s/h) ∧
      ∀ z : ℂ, z.re = 0 → ‖sumAt A x z‖ ≤ K*Real.exp ((t+v)/h)) :
    pointBound L a c h T x (Real.exp ((r+v)/h)) := by
  apply point_mono (point_interpolate G hx (mul_nonneg hK (Real.exp_pos _).le) hb)
  rw [← mul_div_assoc,div_le_iff₀' G.hh]
  have hf := mul_le_mul_of_nonneg_right hg (Real.exp_pos (v/h)).le
  rw [add_div,Real.exp_add] at hf
  rw [add_div,Real.exp_add,add_div,Real.exp_add]
  linarith only [hf]

theorem point_reweight (hp : pointBound L a c h T x C)
    (hb : gauge b h x*C ≤ K) (u : Modes L a c h) :
    |reweight b u T x| ≤ K * Real.sqrt (∫ t, u.out t^2 ∂dx T) := by
  change |gauge b h x * bare u T x| ≤ _
  have hg : 0 < gauge b h x := Real.exp_pos _
  rw [abs_mul,abs_of_pos hg]
  apply (mul_le_mul_of_nonneg_left (hp u) hg.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)

theorem point_cost (H : Medium L a c h) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hp : ∀ x ∈ Icc 0 L, ∃ C, pointBound L a c h T x C ∧ gauge b h x*C ≤ K) :
    Bounded L a c b h T (Real.sqrt L * K) := by
  intro u
  have hx (x) (hx : x ∈ Icc 0 L) :
      |reweight b u T x| ≤ K*Real.sqrt (∫ t, u.out t^2 ∂dx T) := by
    obtain ⟨C,hp,hk⟩ := hp x hx
    exact point_reweight hp hk u
  apply (square_cell_upper H.hL.le (reweight_cont H hb u T) hx).trans_eq
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),mul_pow,
    Real.sq_sqrt H.hL.le,mul_assoc]

end BoundaryControl.Proof.Short
