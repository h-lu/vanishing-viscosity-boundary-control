module

public import Solution.PrefixBessel

/-! The Dirichlet counting inequality from the injectivity of the low-mode projection map. -/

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

variable {f g : ℝ → ℝ} {x y : ℝ} {z : ℂ}
variable {U : Finset (Level x a c h)}

namespace Prefix


theorem high_energy (G : Gapped L a c h) (hx : x ∈ Ioc 0 L) (hg : Smooth x g)
    (hl : g 0 = 0) (hr : g x = 0)
    (ho : ∀ i ∈ G.window R, pair x i.φ g = 0) :
    R * pair x g g ≤ form x a c h g g := by
  have ht := parseval G.H hx hg.continuousOn hr
  apply le_of_tendsto ((show Tendsto
    (fun S : Finset (Level L a c h) => ∑ i ∈ S, (pair x i.φ g)^2) atTop _ from ht).const_mul R)
  refine Eventually.of_forall fun S => ?_
  rw [Finset.mul_sum]
  apply le_trans _ (bessel G hx S hg hl hr)
  refine Finset.sum_le_sum fun i _ => ?_
  rcases lt_or_ge i.energy R with h|h
  · simp [ho i (G.mem_window.mpr h)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

def coefs (U : Finset (Level x a c h)) (d : U → ℝ) (j : Level x a c h) :=
  if h : j ∈ U then d ⟨j,h⟩ else 0

def projection (U : Finset (Level x a c h)) (S : Finset (Level L a c h)) :
    (U → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun d i := ∑ j ∈ U, coefs U d j * pair x i.val.φ j.φ
  map_add' d e := by
    ext i
    rw [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by simp [coefs,hj,add_mul]
  map_smul' r d := by
    ext i
    rw [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by simp [coefs,hj,mul_assoc]

theorem count (G : Gapped L a c h) (hx : x ∈ Ioc 0 L)
    (hU : ∀ j ∈ U, j.energy < R) : U.card ≤ (G.window R).card := by
  suffices hi : Function.Injective (projection U (G.window R)) by
    simpa only [Module.finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro d hd
  have ho : ∀ i ∈ G.window R, pair x i.φ (series U (coefs U d)) = 0 := by
    intro i hi
    rw [pair_series _ _ (i.cont.mono (Icc_subset_Icc le_rfl hx.2))]
    exact congrFun (LinearMap.mem_ker.mp hd) ⟨i,hi⟩
  have hv := high_energy G hx (series_smooth U _) (series_left _ _) (series_right _ _) ho
  rw [series_norm U _ (restrict G.H hx),series_energy U _ (restrict G.H hx),Finset.mul_sum] at hv
  change d = 0
  ext j
  by_contra hn
  apply hv.not_gt
  apply Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_right (hU i hi).le (sq_nonneg _))
  exact ⟨j.val,j.property,mul_lt_mul_of_pos_right (hU _ j.property)
    (sq_pos_of_ne_zero (by simpa [coefs,j.property] using hn))⟩

theorem exact_count (G : Gapped L a c h) (hx : x ∈ Ioc 0 L)
    (hU : ∀ j ∈ U, j.energy ≤ E) (he : E < R) :
    U.card ≤ ((G.window R).filter (fun i => i.energy ≤ E)).card := by
  have ht : ∀ᶠ r in 𝓝[>] E, ∀ i ∈ G.window R, i.energy < r → i.energy ≤ E := by
    rw [eventually_all_finset]
    intro i _
    rcases le_or_gt i.energy E with h|h
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with r hr
    exact fun hr' => False.elim (hr.not_ge hr'.le)
  obtain ⟨r,(hr : E < r),hr',ht⟩ := ((show ∀ᶠ r in 𝓝[>] E, E < r from self_mem_nhdsWithin).and
    (((eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds).and ht)).exists
  apply (count G hx (fun j hj => (hU j hj).trans_lt hr)).trans
  apply Finset.card_le_card
  intro i hi
  have hR := G.mem_window.mpr ((G.mem_window.mp hi).trans hr')
  exact Finset.mem_filter.mpr ⟨hR,ht i hR (G.mem_window.mp hi)⟩

end Prefix

end BoundaryControl.Proof.Short
