module

public import Solution.EdgeLong

/-! The unknown terminal flux in the stress estimate can be absorbed by the positive critical phase. -/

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


theorem absorb {X Y Z : ℝ} (hk : 0 < k)
    (hy : 0 ≤ Y) (hs : Y ≤ X+N*r)
    (hm : M ≤ C) (hp : 0 < C) (hz : k/2 ≤ z)
    (he : z*Z = Y*M) (ht : X*(4*C/k) ≤ Z) (hn : 0 ≤ Z) :
    Z ≤ (4*C*N/k)*r := by
  have h₁ := mul_le_mul_of_nonneg_right hz hn
  have h₂ := (mul_le_mul_of_nonneg_left hm hy).trans (mul_le_mul_of_nonneg_right hs hp.le)
  rw [← mul_div_assoc,div_le_iff₀ hk] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith only [he,h₁,h₂,ht]

def Windows (L : ℝ) (a c : ℝ → ℝ) : Prop :=
  ∃ k N K₀ : ℝ, 0 < k ∧ 0 < N ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ {h E : ℝ}, 0 < h → V a L-E = r^2 → K₀*h ≤ r^2 →
      ∃ y z, Window L y z E r k N (Q L a c h)

variable (B : Band L a c 0)
include B


theorem gap_large (C : ℝ) :
    ∀ᶠ K in atTop, C ≤ Real.exp ((starTime L a - tauReal L a)*K) :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (slope_pos B))).eventually (eventually_ge_atTop _)

theorem phase_large (hz : V a L ∈ Z L a) (hh : 0 < h) (he : 0 < i.energy)
    (hr : V a L-i.energy = r^2) (hs : K*h ≤ r^2)
    (hc : C ≤ Real.exp ((starTime L a-tauReal L a)*K)) :
    i.rightFlux^2*C ≤ Endpoint.charge i := by
  refine mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr ?_)) (sq_nonneg _)
  rw [le_div_iff₀ hh,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hs.trans_eq hr.symm) (slope_pos B).le).trans
    (phase_lower B hz he.le (sub_nonneg.mp ((sq_nonneg _).trans_eq hr.symm)))

theorem window_absorb (hz : V a L ∈ Z L a) (G : Gapped L a c h)
    (U : Window L y z i.energy r k N (Q L a c h))
    (hr : V a L-i.energy = r^2) (hs : K*h ≤ r^2) (hn : B.N ≤ K)
    (hp : 0 < γ) (hd : γ/2 ≤ x)
    (he : x*Endpoint.charge i = i.stress y * multiplier L h y a c i.energy)
    (hC : C = 2*Real.exp (starTime L a*B.N))
    (hc : 4*C/γ ≤ Real.exp ((starTime L a-tauReal L a)*K)) :
    Endpoint.charge i ≤ (4*C*N/γ)*r := by
  have he' := sub_nonneg.mp ((show 0 ≤ r^2/2 by positivity).trans U.fall)
  have hy : 0 ≤ i.stress y := add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr he') (sq_nonneg _))
  have hv : i.energy+h*B.N ≤ V a L := by
    linarith only [hr,hs,mul_le_mul_of_nonneg_right hn G.hh.le]
  exact absorb hp hy
    (stress_local B G.hh i ⟨U.left,U.total.le⟩ (mul_pos U.large_pos U.size).le U.upper)
    ((multiplier_bound B U G.hh hv).trans_eq hC.symm) (by rw [hC]; positivity)
    hd he (phase_large B hz G.hh (G.positive i) hr hs hc) (charge_nonneg _)

theorem deep_windows (hz : V a L ∈ Z L a) (hw : Windows L a c) : Deep L a c := by
  obtain ⟨k,N,K₀,hk,hn,hw⟩ := hw
  obtain ⟨M,hm,h₁,h₂,h₃⟩ := constants hk hn
  obtain ⟨γ,hγ,ha⟩ := flux_connection M
  obtain ⟨R,hR,hr⟩ := ha (γ/2) (half_pos hγ)
  let C := 2*Real.exp (starTime L a*B.N)
  have hp : 0 < C := by unfold C; positivity
  obtain ⟨K,hl,hd,he,hc⟩ := ((eventually_ge_atTop (max 1 K₀)).and
    ((length_threshold hk N R).and ((eventually_ge_atTop B.N).and
      (gap_large B (4*C/γ))))).exists
  have hK := (le_max_left _ _).trans hl
  refine ⟨K,4*C*N/γ,hK,by positivity,?_⟩
  filter_upwards [hw] with r hw h G i hi hs
  obtain ⟨y,z,U⟩ := hw G.hh hi
    ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hl) G.hh.le).trans hs)
  obtain ⟨b,hu,hb⟩ := window_long U B G.hh hm h₁ h₂ h₃ (zero_lt_one.trans_le hK) hd hs
  obtain ⟨x,hx,hg⟩ := hr G i U.left hu hb
  exact window_absorb B hz G U hi hs he hγ (by linarith [(abs_lt.mp hx).1]) hg rfl hc

end BoundaryControl.Proof.Endpoint.Edge
