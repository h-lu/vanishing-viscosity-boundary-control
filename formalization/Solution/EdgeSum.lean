module

public import Solution.QuadraticWindow

/-! Uniform tight control of the actual weighted finite sums at a terminal contact. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


theorem deep_sum (G : Gapped L a c h) (hh : h ≤ 1) (hr : 0 < r) (hM : 0 < M)
    (hs : ∀ i ∈ S, i.energy ≤ V a L ∧ Endpoint.charge i ≤ M*r) :
    (∑ i ∈ S, Endpoint.weighted i) ≤ M*r*V a L*G.B.traceBudget := by
  have hv := v_pos G.B
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.trace_budget hh S) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨he,hc⟩ := hs i hi
  refine (mul_le_mul_of_nonneg_left hc G.hh.le).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (G.positive i)]
  have := G.hh
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ h*(M*r))).trans_eq (by ring)

variable (B : Band L a c 0)
include B


theorem edge_sum (hz : V a L ∈ Z L a) :
    ∃ K M : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ S : Finset (Level L a c h), (∀ i ∈ S, |i.energy-V a L| ≤ r^2) →
      (∑ i ∈ S, Endpoint.weighted i) ≤ Real.exp (starTime L a*K)*(20*r^3) +
        M*r*V a L*B.traceBudget := by
  obtain ⟨K,M,hK,hM,hd⟩ := deep B hz
  obtain ⟨ρ,hρ,hdeep⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hd
  have hp := zero_lt_one.trans_le hK
  refine ⟨K,M,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hρ] with r hr
  filter_upwards [shallow B hr.1 hp.le,B.eventually_gap,Ioc_mem_nhdsGT zero_lt_one]
    with h hs hg hh S hi
  let G : Gapped L a c h := ⟨B,hh.1,hg⟩
  let P (i : Level L a c h) := V a L-i.energy ≤ K*h
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  apply add_le_add (hs _ (fun i hj => hi _ (Finset.mem_filter.mp hj).1)
    (fun i hj => (Finset.mem_filter.mp hj).2))
  apply deep_sum G hh.2 hr.1 hM
  intro i hj
  obtain ⟨hj,hk⟩ := Finset.mem_filter.mp hj
  have hl : K*h < V a L-i.energy := lt_of_not_ge hk
  have hn := (mul_pos hp hh.1).trans hl
  have hs : V a L-i.energy ≤ r^2 := by linarith [(abs_le.mp (hi i hj)).1]
  have hm := Real.sqrt_le_iff.mpr ⟨hr.1.le,hs⟩
  have hx := Real.sq_sqrt hn.le
  have hq : Real.sqrt (V a L-i.energy) ∈ Ioc 0 ρ :=
    ⟨Real.sqrt_pos_of_pos hn,hm.trans hr.2⟩
  exact ⟨(sub_pos.mp hn).le,(hdeep hq G i hx.symm (hl.le.trans_eq hx.symm)).trans
    (mul_le_mul_of_nonneg_left hm hM.le)⟩

theorem no_atom (hz : V a L ∈ Z L a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Finset (Level L a c h),
      (∀ i ∈ S, |i.energy-V a L| ≤ δ) → (∑ i ∈ S, Endpoint.weighted i) ≤ ε := by
  obtain ⟨K,M,ha⟩ := edge_sum B hz
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), Real.exp (starTime L a*K)*(20*r^3) +
        M*r*V a L*B.traceBudget ≤ ε :=
    (show Continuous (fun r : ℝ => Real.exp (starTime L a*K)*(20*r^3) +
        M*r*V a L*B.traceBudget) by fun_prop).continuousWithinAt.tendsto.eventually_le_const
      (by simpa)
  obtain ⟨r,hr,hb,hc⟩ := (ha.and (ht.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from
    self_mem_nhdsWithin))).exists
  exact ⟨r^2,by positivity,hr.mono fun _ hi S hs => (hi S hs).trans hb⟩

end BoundaryControl.Proof.Endpoint.Edge
