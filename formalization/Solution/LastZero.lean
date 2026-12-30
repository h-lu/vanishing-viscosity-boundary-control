module

public import Solution.Offset

/-! The last zero separates the estimates. The closed suffix includes a possible zero at the right endpoint. -/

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


theorem last_zero (hL : 0 < L) (hb : ContinuousOn b (Icc 0 L)) (hm : m L b = 0) :
    ∃ y ∈ Icc 0 L, b y = 0 ∧
      ((∀ t ∈ Icc y L, b t ≤ 0) ∨ (y < L ∧ ∀ t ∈ Icc y L, 0 ≤ b t)) := by
  let y := lastAllowed L b 0
  have hy := allowed_greatest hL hb hm.le
  have hy₀ : y ∈ Icc 0 L := hy.1.1
  have hz : b y = 0 := (V_zero_iff _ _).mp (le_antisymm hy.1.2 (sq_nonneg _))
  have hg (t) (ht : t ∈ Icc y L) (hh : b t = 0) : t ≤ y :=
    hy.2 ⟨⟨hy₀.1.trans ht.1,ht.2⟩,((V_zero_iff _ _).mpr hh).le⟩
  have hc := hb.mono (Icc_subset_Icc hy₀.1 (le_refl L))
  refine ⟨y,hy₀,hz,?_⟩
  rcases le_or_gt (b L) 0 with h|h
  · left
    intro t ht
    by_contra! hp
    obtain ⟨r,hr,he⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr ht.2)
      (left_mem_Icc.mpr ht.2) (hc.mono (Icc_subset_Icc ht.1 le_rfl)) ⟨h,hp.le⟩
    have ht' := ht.1.trans hr.1
    have hh := hg _ ⟨ht',hr.2⟩ he
    exact hp.ne' ((congrArg b (le_antisymm (hr.1.trans hh) ht.1)).trans hz)
  right
  refine ⟨hy₀.2.lt_of_ne (fun e => h.ne' (e ▸ hz)),fun t ht => ?_⟩
  by_contra! hp
  obtain ⟨r,hr,he⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr ht.2)
    (right_mem_Icc.mpr ht.2) (hc.mono (Icc_subset_Icc ht.1 le_rfl)) ⟨hp.le,h.le⟩
  have hh := hg _ ⟨ht.1.trans hr.1,hr.2⟩ he
  exact hp.ne ((congrArg b (le_antisymm (hr.1.trans hh) ht.1)).trans hz)

theorem Shift.at_zero (H : Shift L a c b f μ)
    (hy : y ∈ Icc 0 L) (hz : b y = 0) : m L a = μ ∧ μ ∈ Icc (m L a) (V a L) := by
  have he := H.minimum
  rw [(m_zero_iff H.hL H.hb.continuousOn).mpr ⟨y,hy,hz⟩,zero_add] at he
  exact ⟨he,he.le,he.symm.trans_le (m_le H.ha.continuousOn (right_mem_Icc.mpr H.hL.le))⟩

theorem Shift.d_le (H : Shift L a c b f μ) (hy : y ∈ Icc 0 L) (hz : b y = 0) :
    d L a μ ≤ P L a-P y a := by
  have ha := H.ha.continuousOn
  have hx := allowed_greatest H.hL ha (H.at_zero hy hz).1.le
  have hl : y ≤ lastAllowed L a μ :=
    hx.2 ⟨hy,by rw [H.hv y hy,(V_zero_iff _ _).mpr hz,zero_add]⟩
  rw [P,P,d,cell_diff (cont_p ha) hy (right_mem_Icc.mpr hy.2)]
  have h₁ := hx.1.1
  have hu := Icc_subset_Icc h₁.1 (le_refl L)
  apply le_trans _ (intervalIntegral.integral_mono_interval hl h₁.2 le_rfl
    (Eventually.of_forall (fun _ => p_nonneg a _)) (((cont_p ha).mono
      (Icc_subset_Icc hy.1 le_rfl)).intervalIntegrable_of_Icc hy.2))
  apply intervalIntegral.integral_mono_on h₁.2
    ((((cont_V ha).sub continuousOn_const).sqrt.mono hu).intervalIntegrable_of_Icc h₁.2)
    (((cont_p ha).mono hu).intervalIntegrable_of_Icc h₁.2)
  intro t _
  exact (Real.sqrt_le_sqrt (sub_le_self (V a t) H.hm)).trans_eq (Real.sqrt_sq (p_nonneg _ _))

end BoundaryControl.Proof.Short
