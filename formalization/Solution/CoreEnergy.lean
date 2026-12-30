module

public import Solution.ContactLaw

/-! A fixed compact interval of positive energies containing every contact in its interior. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Distribution

open Spectrum Turning Short Wave Average Edge
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {U W₀ : Set ℝ}


def core (L : ℝ) (a : ℝ → ℝ) := Icc (m L a/2) (V a L+1)

def inside (S : Finset (Level L a c h)) := S.filter fun i => i.energy ∈ core L a

def exterior (S : Finset (Level L a c h)) := S.filter fun i => i.energy ∉ core L a

theorem split {X : Type} [AddCommMonoid X] (f : Level L a c h → X)
    (S : Finset (Level L a c h)) :
    (∑ i ∈ inside S, f i) + ∑ i ∈ exterior S, f i = ∑ i ∈ S, f i :=
  Finset.sum_filter_add_sum_filter_not _ _ _

theorem compact_core (L : ℝ) (a : ℝ → ℝ) : IsCompact (core L a) := isCompact_Icc

variable (B : Band L a c 0)
include B


theorem core_pos (hx : x ∈ core L a) : 0 < x := (half_pos (low B)).trans_le hx.1

theorem core_contains : Z L a ⊆ interior (core L a) := by
  intro x hx
  rw [core,interior_Icc]
  exact ⟨(half_lt_self (low B)).trans_le hx.1.1,hx.1.2.trans_lt (lt_add_one _)⟩

theorem exterior_charge (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h),
      (∑ i ∈ exterior S, Endpoint.charge i) ≤ ε :=
  (outside B isOpen_interior (core_contains B) he).mono
    fun _ h _ => h _ (fun _ hi hh => (Finset.mem_filter.mp hi).2 (interior_subset hh))

theorem core_transfer (hf : ∀ x, f x ∈ Icc 0 1)
    (hr : Tendsto (fun p : Stage L a c => sampled f p.set) (stages L a c) (𝓝 r)) :
    Tendsto (fun p : Stage L a c => sampled f (inside p.set)) (stages L a c) (𝓝 r) := by
  have ht : Tendsto (fun p : Stage L a c => sampled f (exterior p.set)) (stages L a c)
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    rw [stages_iff]
    filter_upwards [exterior_charge B (half_pos he),Ioc_mem_nhdsGT zero_lt_one] with h hp hh
    refine Eventually.of_forall fun S => ?_
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sampled_nonneg hh.1 (fun _ => (hf _).1) _)]
    refine lt_of_le_of_lt ?_ ((hp S).trans_lt (half_lt_self he))
    exact Finset.sum_le_sum fun i _ => (mul_le_of_le_one_right (weighted_nonneg hh.1 i)
      (hf _).2).trans (mul_le_of_le_one_left (charge_nonneg i) hh.2)
  have h := hr.sub ht
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  exact sub_eq_of_eq_add (split _ p.set).symm


theorem core_limit (hc : Continuous f) (hf : ∀ x, f x ∈ Icc 0 1) :
    ∃ r : ℝ, Tendsto (fun p : Stage L a c => sampled f (inside p.set)) (stages L a c) (𝓝 r) := by
  obtain ⟨r,hr⟩ := convergence B hc hf one_pos
  exact ⟨r,core_transfer B hf hr⟩

theorem core_total :
    ∃ r : ℝ, 0 ≤ r ∧ (0 < r ↔ 0 < volume (Z L a)) ∧
    Tendsto (fun p : Stage L a c => ∑ i ∈ inside p.set, Endpoint.weighted i)
      (stages L a c) (𝓝 r) := by
  obtain ⟨r,hr,hv,ht⟩ := total B
  refine ⟨r,hr,hv,?_⟩
  simpa only [sampled,mul_one] using core_transfer B (r := r) (f := fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (by simpa only [sampled,mul_one] using ht)

theorem bounded :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in stages L a c, (∑ i ∈ p.set, Endpoint.weighted i) ≤ M := by
  obtain ⟨r,hr,_,ht⟩ := total B
  exact ⟨r+1,by positivity,ht.eventually_le_const (lt_add_one _)⟩

end BoundaryControl.Proof.Endpoint.Distribution
