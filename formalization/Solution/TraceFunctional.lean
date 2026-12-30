module

public import Solution.Stages

/-! Positive weighted sums on the compact reciprocal-energy interval. Uniform approximation suffices for convergence. -/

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


def tally (f : ℝ → ℝ) (x : Stage L a c) :=
  ∑ j ∈ x.set, x.h / j.energy * f j.energy⁻¹

def Converges (L : ℝ) (a c f : ℝ → ℝ) : Prop :=
  ∃ t : ℝ, Tendsto (tally f) (stages L a c) (𝓝 t)

def range (L : ℝ) (a : ℝ → ℝ) := Icc 0 (Band.gap L a 0)⁻¹

variable {f g : ℝ → ℝ}

theorem in_range (G : Gapped L a c h) (i : Level L a c h) : i.energy⁻¹ ∈ range L a :=
  ⟨(inv_pos.mpr (G.positive i)).le,inv_anti₀ G.B.gap_pos (G.energy i)⟩

theorem tally_congr (B : Band L a c 0) (he : EqOn f g (range L a)) :
    tally f =ᶠ[stages L a c] tally g := by
  filter_upwards [staged B] with x hx
  obtain ⟨G⟩ := hx
  exact Finset.sum_congr rfl fun i _ => by rw [he (in_range G i)]

theorem tally_bound (G : Gapped L a c h) (S : Finset (Level L a c h))
    (he : ∀ y ∈ range L a, |f y-g y| ≤ ε) :
    |tally f ⟨h,S⟩ - tally g ⟨h,S⟩| ≤ weight S 0 * ε := by
  rw [tally,tally,← Finset.sum_sub_distrib,weight,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  change |h/i.energy*_ - h/i.energy*_| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (div_pos G.hh (G.positive i)),add_zero]
  exact mul_le_mul_of_nonneg_left (he _ (in_range G i)) (div_pos G.hh (G.positive i)).le

theorem Converges.plus (hf : Converges L a c f) (hg : Converges L a c g) :
    Converges L a c (fun x => f x+g x) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u+v,(hu.add hv).congr (fun x => by simp [tally,mul_add,Finset.sum_add_distrib])⟩

theorem Converges.scale (hf : Converges L a c f) (r : ℝ) :
    Converges L a c (fun x => r*f x) := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨r*u,(hu.const_mul r).congr (fun x => ?_)⟩
  rw [tally,tally,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Converges.diff (hf : Converges L a c f) (hg : Converges L a c g) :
    Converges L a c (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.plus (hg.scale (-1))

theorem Converges.same (hf : Converges L a c f) (B : Band L a c 0)
    (he : EqOn f g (range L a)) : Converges L a c g := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨u,hu.congr' (tally_congr B he)⟩

theorem approximable (B : Band L a c 0)
    (hf : ∀ ε > (0:ℝ), ∃ g, Converges L a c g ∧ ∀ y ∈ range L a, |g y-f y| ≤ ε) :
    Converges L a c f := by
  apply converge_close
  intro ε hε
  have ht := trace_nonneg L a 0
  have hp : 0 < trace L a 0+1 := by positivity
  obtain ⟨g,⟨v,hv⟩,hg⟩ := hf (ε/2/(trace L a 0+1)) (by positivity)
  refine ⟨v,?_⟩
  filter_upwards [staged B,(weight_limit B (r := 0) le_rfl).eventually_le_const
    (lt_add_one _),Metric.tendsto_nhds.mp hv (ε/2) (by positivity)] with x hx hw hv'
  obtain ⟨G⟩ := hx
  have h := (tally_bound G x.set hg).trans (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [mul_div_cancel₀ _ hp.ne'] at h
  change |tally g x - tally f x| ≤ _ at h
  rw [Real.dist_eq] at hv'
  rw [abs_lt] at hv'
  rw [abs_le] at h ⊢
  constructor <;> linarith

end BoundaryControl.Proof.Short
