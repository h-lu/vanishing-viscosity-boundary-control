module

public import Solution.TrialPower

/-! The spectral trace has a uniform O(h) error. A directed compact cover selects a finite set of actual levels for every prescribed shift. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x z δ : ℝ} {a c u v : ℝ → ℝ}

private theorem error_balance {κ k J e r : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hk : κ ≤ k) (hJ : 0 < J) (he : 0 ≤ e)
    (hr : r = (2*k)⁻¹ - ((2 + J/(4*κ^2))*h + e/κ)) :
    r*(2*k+h*J) < 1-2*(e+k*h) := by
  have hp := hκ.trans_le hk
  have hr' : r ≤ (2*κ)⁻¹ := by
    rw [hr]
    exact (sub_le_self _ (by positivity)).trans
      (inv_anti₀ (by positivity) (by gcongr))
  have h₁ : r*(h*J) ≤ h*J/(2*κ) := by
    rw [div_eq_mul_inv,mul_comm (h*J)]
    exact mul_le_mul_of_nonneg_right hr' (by positivity)
  have h₂ : h*J/(2*κ) + 2*e ≤ 2*k*(J/(4*κ^2)*h+e/κ) := by
    calc
      _ = 2*κ*(J/(4*κ^2)*h+e/κ) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
  have h₃ := congrArg (· * (2*k)) hr
  simp only [sub_mul,inv_mul_cancel₀ (show 2*k ≠ 0 by positivity)] at h₃
  linarith [mul_pos hp hh]

namespace Band

variable (B : Band L a c δ)

def edgeSum (L κ h x : ℝ) := edge κ h x + edge κ h (L-x)
def loss (h x : ℝ) := (2 + B.J/(4*(κ L a δ)^2))*h + edgeSum L (κ L a δ) h x / κ L a δ
def A := (2 + B.J/(4*(κ L a δ)^2))*L + 4/(κ L a δ)^2

theorem a_pos : 0 < B.A := by
  have := B.κ_pos
  have := B.j_pos
  have := B.hL
  unfold A
  positivity

theorem loss_cont (h : ℝ) : Continuous (B.loss h) := by
  unfold loss edgeSum edge
  fun_prop

theorem loss_integral (hh : 0 < h) :
    (∫ x, B.loss h x ∂dx L) ≤ h * B.A := by
  let k := κ L a δ
  have hk : 0 < k := B.κ_pos
  have h₀ : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr B.hL.le
  have h₁ := (integrable_dx (L := L) (envelope_cont k h 0).continuousOn)
  have h₂ := (integrable_dx (L := L) (envelope_cont k h L).continuousOn)
  have hs : (∫ x, edgeSum L k h x ∂dx L) ≤ 2*h/k + 2*h/k := by
    apply le_trans _ (add_le_add (envelope_l1 hk hh h₀)
      (envelope_l1 hk hh (right_mem_Icc.mpr B.hL.le)))
    rw [← integral_add h₁ h₂]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ae_Icc L] with y hy
    rw [edgeSum,envelope,envelope,sub_zero,abs_of_nonneg hy.1,
      abs_of_nonpos (sub_nonpos.mpr hy.2),neg_sub]
    rfl
  have hi : Continuous (fun x => edgeSum L k h x / k) := by unfold edgeSum edge; fun_prop
  unfold loss
  rw [integral_add (integrable_const _) (integrable_dx hi.continuousOn),int_const_dx B.hL.le,
    integral_div]
  have := div_le_div_of_nonneg_right hs hk.le
  exact (add_le_add_right this _).trans_eq (by
    change L * ((2+B.J/(4*k^2))*h) + (2*h/k + 2*h/k)/k = h*((2+B.J/(4*k^2))*L + 4/k^2)
    ring)

theorem χ_lower (hh : 0 < h) (hp : ∀ i : Level L a c h, 0 < i.energy + z)
    (hz : δ ≤ z) (hx : x ∈ Icc 0 L) :
    ∃ S : Finset (Level L a c h), rootInv a z x - B.loss h x < χ S z x := by
  let k := root a z x
  let f := trial L (κ L a δ) k h x
  have hk : κ L a δ ≤ k := B.κ_le hz hx
  rcases lt_or_ge (rootInv a z x - B.loss h x) 0 with hq|hq
  · exact ⟨∅,hq.trans_le (χ_nonneg ∅ hh hp _)⟩
  refine shifted_gt (u := f) (B.medium hh) hp hx (trial_smooth hh L _ k x).contDiffOn
    (trial_left L _ k h x) (trial_right L _ k h x) ?_
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (B.trial_energy hh hz hx) hq)
  rw [mul_left_comm _ h]
  apply mul_lt_mul_of_pos_left _ hh
  exact lt_of_lt_of_le (error_balance hh B.κ_pos hk B.j_pos
    (show 0 ≤ edgeSum L (κ L a δ) h x from
      add_nonneg (edge_pos _ _ _).le (edge_pos _ _ _).le) rfl)
        (trial_center B.κ_pos hh hk hx)

theorem weight_lower (hh : 0 < h) (hp : ∀ i : Level L a c h, 0 < i.energy + z)
    (hz : δ ≤ z) :
    ∃ S : Finset (Level L a c h), trace L a z - h*B.A ≤ weight S z := by
  classical
  let U := fun S : Finset (Level L a c h) =>
    {x : Icc (0:ℝ) L | rootInv a z x - B.loss h x < χ S z x}
  have hc := rootInv_cont B.ha.continuousOn (B.shifted hz)
  have ho (S) : IsOpen (U S) :=
    isOpen_lt (hc.sub (B.loss_cont h).continuousOn).domRestrict (χ_cont S z).domRestrict
  have hcover : (univ : Set (Icc (0:ℝ) L)) ⊆ ⋃ S, U S := by
    intro x _
    exact mem_iUnion.mpr (B.χ_lower hh hp hz x.property)
  have hm : Monotone U := by
    intro S R hs x hx
    exact lt_of_lt_of_le hx (Finset.sum_le_sum_of_subset_of_nonneg hs
      (f := fun i => h/(i.energy+z) * i.φ x ^ 2)
      (fun i _ _ => mul_nonneg (div_nonneg hh.le (hp i).le) (sq_nonneg _)))
  obtain ⟨S,hS⟩ := isCompact_univ.elim_directed_cover U ho hcover hm.directed_le
  have hl := integrable_dx (L := L) (B.loss_cont h).continuousOn
  refine ⟨S,?_⟩
  apply le_trans (sub_le_sub_left (B.loss_integral hh) _)
  rw [trace,← integral_sub (integrable_dx hc) hl,← χ_integral]
  apply integral_mono_ae ((integrable_dx hc).sub hl) (integrable_dx (χ_cont _ _))
  filter_upwards [ae_Icc L] with x hx
  exact le_of_lt (hS (mem_univ (⟨x,hx⟩ : Icc (0:ℝ) L)))

include B in
theorem gap_energy (hh : 0 < h) (hb : ∀ y ∈ Icc 0 L, gap L a δ ≤ Q L a c h y + δ)
    (hz : δ ≤ z) (i : Level L a c h) : 0 < i.energy + z := by
  have he := i.energy_lower (B.medium hh) (μ := gap L a δ - δ)
    (fun y hy => sub_le_iff_le_add.mpr (hb y hy))
  linarith [B.gap_pos]

open scoped Classical in
theorem weight_estimates :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ≥ δ,
      (∀ S : Finset (Level L a c h), weight S z ≤ (1+h*B.C)*trace L a z) ∧
      (∀ᶠ S : Finset (Level L a c h) in atTop, trace L a z - h*B.A ≤ weight S z) := by
  classical
  filter_upwards [B.eventually_gap,self_mem_nhdsWithin] with h hb (hh : 0 < h) z hz
  have hp := B.gap_energy hh hb hz
  obtain ⟨S,hS⟩ := B.weight_lower hh hp hz
  exact ⟨fun S => B.weight_upper hh hb S hz,eventually_atTop.mpr
    ⟨S,fun R hs => hS.trans (weight_mono S hs hh hp)⟩⟩

end Band

end BoundaryControl.Proof.Spectrum
