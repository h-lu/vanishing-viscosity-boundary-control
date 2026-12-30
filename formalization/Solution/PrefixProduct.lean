module

public import Solution.PrefixRank

/-! Comparison of determinant products by pairing levels below any common energy cutoff. -/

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


open Spectrum.Determinant

def major (z : ℂ) (E : ℝ) := max 1 ‖atom E z‖

theorem major_one (z : ℂ) (E : ℝ) : 1 ≤ major z E := le_max_left _ _
theorem major_pos (z : ℂ) (E : ℝ) : 0 < major z E := zero_lt_one.trans_le (major_one z E)

theorem major_mono (z : ℂ) (hr : 0 < r) (he : r ≤ E) : major z E ≤ major z r := by
  have he' := hr.trans_le he
  have hf : 0 ≤ r/E := by positivity
  have hg : 0 ≤ 1-r/E := sub_nonneg.mpr ((div_le_one he').mpr he)
  have h₁ := Complex.ofReal_ne_zero.mpr hr.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr he'.ne'
  have h : atom E z = (↑(r/E):ℂ)*atom r z+↑(1-r/E) := by
    unfold atom
    push_cast
    field_simp
    ring
  refine max_le (major_one _ _) ?_
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hf,abs_of_nonneg hg]
  have hk : ‖atom r z‖ ≤ major z r := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left hk hf,
    mul_le_mul_of_nonneg_left (major_one z r) hg]

theorem subproduct (G : Gapped L a c h) (hx : x ∈ Ioc 0 L) (z : ℂ)
    (U : Finset (Level x a c h)) (hu : ∀ j ∈ U, j.energy < R) :
    ∃ S ⊆ G.window R, S.card = U.card ∧ (∀ i ∈ S, ∃ j ∈ U, i.energy ≤ j.energy) ∧
      ∏ j ∈ U, major z j.energy ≤ ∏ i ∈ S, major z i.energy := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      exact ⟨∅,by simp⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image U Level.energy h
    obtain ⟨S,hS,hcard,hcover,hprod⟩ :=
      ih (U.erase j) (Finset.erase_ssubset hj) (fun _ hk => hu _ (Finset.mem_of_mem_erase hk))
    have hu' := exact_count G hx hmax (hu _ hj)
    have hlt := Finset.card_lt_card (Finset.erase_ssubset hj)
    have hne : ¬ (G.window R).filter (fun i => i.energy ≤ j.energy) ⊆ S := by
      intro hs
      exact hlt.not_ge (hu'.trans ((Finset.card_le_card hs).trans_eq hcard))
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hne
    obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
    refine ⟨insert i S,Finset.insert_subset hi hS,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi',hcard,Finset.card_erase_add_one hj]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨_,hj,hij⟩
      obtain ⟨l,hl,hkl⟩ := hcover k hk
      exact ⟨l,Finset.mem_of_mem_erase hl,hkl⟩
    rw [Finset.prod_insert hi',← Finset.mul_prod_erase U _ hj]
    exact mul_le_mul (major_mono _ (G.positive i) hij) hprod
      (Finset.prod_nonneg fun _ _ => (major_pos _ _).le) (major_pos _ _).le

theorem product_bound (G : Gapped L a c h) (hx : x ∈ Ioc 0 L) (z : ℂ)
    (U : Finset (Level x a c h)) (hu : ∀ j ∈ U, j.energy < R) :
    ‖poly U z‖ ≤ ∏ i ∈ G.window R, major z i.energy := by
  obtain ⟨S,hS,_,_,hp⟩ := subproduct G hx z U hu
  rw [poly,norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_right 1 _)).trans
  exact hp.trans (Finset.prod_le_prod_of_subset_of_one_le₀ hS (fun _ _ => (major_pos _ _).le)
    (fun _ _ _ => major_one _ _))

end Prefix

end BoundaryControl.Proof.Short
