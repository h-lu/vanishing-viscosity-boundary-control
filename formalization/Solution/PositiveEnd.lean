module

public import Solution.PoleTest

/-! Positive final segment, including the all-positive case and a last zero strictly before the right endpoint. -/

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

variable {y : ℝ}

variable {k η θ U : ℝ}


theorem positive_enclosure (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L)
    (hn : ∀ t ∈ Icc y L, 0 ≤ b t) (ht : 0 < T) (ht' : T+tauReal y a < tauReal L a)
    (hε : 0 < ε) (he : μ*T + L*Real.sqrt μ < ε/5) :
    ∃ r, Enclosed L b f T r ε := by
  obtain ⟨B⟩ := H.band
  obtain ⟨D⟩ := pole_choice B ht' hε
  have h₁ : 0 < ε/5 := by positivity
  have hs : T < tauReal L a := (le_add_of_nonneg_right (tau_nonneg y a)).trans_lt ht'
  obtain ⟨Ω,J,hq,hg⟩ := timing_choice B ht hs.le (lt_min D.hη h₁)
  rw [lt_min_iff] at hq
  refine ⟨baseGain L a c T Ω + offset a b y,
    (D.cost_lower B H hy J (hg hs) (fun _ => hq.1)).and ?_⟩
  apply rate_of_points H (r := baseGain L a c T Ω + offset a b y +
      L*Real.sqrt μ + 2*loss L a c T Ω + ε/5) (by linarith [hq.2])
  filter_upwards [J.left_point B h₁] with h hu x hx
  refine ⟨_,hu x hx,?_⟩
  have hu := (H.offset_mono hx (right_mem_Icc.mpr H.hL.le) hx.2).trans (H.suffix_plus hy hn)
  unfold offset at hu ⊢
  linarith only [hu]

theorem positive_end (hL : 0 < L) (hb : ContDiffOn ℝ ∞ b (Icc 0 L))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hy : y ∈ Ico 0 L) (hz : b y = 0)
    (hn : ∀ t ∈ Icc y L, 0 ≤ b t) (ht : 0 < T) :
    ∃ r, ExponentialRate L b f T r := by
  apply rate_exists
  intro ε hε
  obtain ⟨μ,a,c,H,he,hs⟩ := suffix_shift hL hb hf hy hz T (by positivity : 0 < ε/5)
  exact positive_enclosure H (Ico_subset_Icc_self hy) hn ht hs hε he

theorem positive_subcritical (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hp : Positive L a)
    (ht : 0 < T) (ht' : ENNReal.ofReal T < uniformTime L a c) :
    ∃ r, 0 < r ∧ ExponentialRate L a c T r := by
  have hx : 0 ∈ Icc (0:ℝ) L := left_mem_Icc.mpr hL.le
  have H : Shift L a c a c 0 := ⟨hL,ha,hc,ha,hc,le_rfl,hp,fun _ _ => (add_zero _).symm,
    fun _ _ => rfl⟩
  rw [(positive_threshold L a c hL ha hc hp).1,tau_of_sign ha.continuousOn (.inl hp),← tauReal,
    ENNReal.ofReal_lt_ofReal_iff (tauReal_pos hL ha.continuousOn (.inl hp))] at ht'
  have hs : T + tauReal 0 a < tauReal L a := by simpa [tauReal,dx] using ht'
  obtain ⟨r,hr⟩ := rate_exists (fun ε hε =>
    positive_enclosure H hx (fun x hx => (hp _ hx).le) ht hs hε (by simp; positivity))
  obtain ⟨B⟩ := H.band
  obtain ⟨Ω,J,_,hg⟩ := timing_choice B ht ht'.le one_pos
  have hu := half_pos (hg ht')
  obtain ⟨D⟩ := pole_choice B hs hu
  have hl := D.cost_lower B H hx J (hg ht') (fun h => False.elim (lt_irrefl _ h))
  refine ⟨r,rate_positive hr ?_ hl,hr⟩
  rw [offset,F_positive hp hx,sub_self,add_zero]
  linarith only [hu]

end BoundaryControl.Proof.Short
