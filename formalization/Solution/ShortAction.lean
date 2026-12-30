module

public import Solution.CompactGain

/-! Attainment of the short-time endpoint rate on the same compact set of admissible positions and energies as in (1.5). -/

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


def action (L : ℝ) (a c : ℝ → ℝ) (T Ω E : ℝ) :=
  P L a + gainLimit L a c T Ω E - 2*d L a E

def peak (L : ℝ) (a c : ℝ → ℝ) (T Ω : ℝ) :=
  sSup (action L a c T Ω '' Icc (m L a) (V a L))

namespace Timing
variable (J : Timing L a c T Ω)
include J

theorem peak_greatest (B : Band L a c 0) :
    IsGreatest (action L a c T Ω '' Icc (m L a) (V a L)) (peak L a c T Ω) := by
  have ha := B.ha.continuousOn
  let f := fun z : ℝ × ℝ =>
    pairAction L a z - A L a z.2 + gainLimit L a c T Ω z.2
  have hc : ContinuousOn f (allowedPairs L a) :=
    ((cont_pairAction B.hL ha).sub ((cont_A B.hL ha).comp continuous_snd).continuousOn).add
      ((J.gain_cont B).comp continuous_snd.continuousOn
        (fun z hz => B.m_pos.le.trans hz.1.2.1))
  obtain ⟨z,hz,hmax⟩ := (allowed_compact ha).exists_isMaxOn (allowed_nonempty B.hL ha) hc
  have h : IsGreatest (action L a c T Ω '' Icc (m L a) (V a L))
      (action L a c T Ω z.2) := by
    refine ⟨⟨z.2,hz.1.2,rfl⟩,?_⟩
    rintro _ ⟨E,hE,rfl⟩
    have he : f (lastAllowed L a E,E) ≤ f z := hmax (allowed_last B.hL ha hE)
    have hu := pairAction_le B.hL ha hz
    simp only [f,pairAction_last,G] at he hu
    unfold action
    linarith
  rwa [peak,h.csSup_eq]

theorem peak_le (B : Band L a c 0) (hE : E ∈ Icc (m L a) (V a L)) :
    action L a c T Ω E ≤ peak L a c T Ω := (J.peak_greatest B).2 ⟨E,hE,rfl⟩

theorem tail_estimate (B : Band L a c 0) (G : Gapped L a c h)
    (hs : span S Ω ≤ T)
    (hc : ∀ E ∈ Icc 0 (V a L), |gain S T Ω E - gainLimit L a c T Ω E| ≤ ε)
    (hr : m L a ≤ r) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ T/2) :
    P L a + gain S T Ω r - 2*d L a r ≤
      peak L a c T Ω + ε + δ*V a L - δ*r := by
  have ha := B.ha.continuousOn
  have hv := m_le ha (right_mem_Icc.mpr B.hL.le)
  rcases le_total r (V a L) with hx|hx
  · have h₁ := (abs_le.mp (hc _ ⟨B.m_pos.le.trans hr,hx⟩)).2
    have h₂ := J.peak_le B ⟨hr,hx⟩
    unfold action at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hx hd]
  have h₁ := (abs_le.mp (hc _ ⟨B.m_pos.le.trans hv,le_rfl⟩)).2
  have h₂ := J.peak_le B ⟨hv,le_rfl⟩
  have h₃ := (gain_increment G J.ht hs (B.m_pos.le.trans hv) hx).2
  simp only [action,d,full_allowed B.hL ha hx,full_allowed B.hL ha (le_refl (V a L)),
    intervalIntegral.integral_same] at h₂ ⊢
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hx)]

theorem action_shifted (B : Band L a c 0) (G : Gapped L a c h)
    (hs : span S Ω ≤ T)
    (hc : ∀ E ∈ Icc 0 (V a L), |gain S T Ω E - gainLimit L a c T Ω E| ≤ ε)
    (hr : 0 ≤ r) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ T/2) (he : m L a ≤ r+2*δ) :
    P L a + gain S T Ω r - 2*d L a (r+2*δ) ≤
      peak L a c T Ω + ε + δ*(V a L+2*T) - δ*r := by
  have hg := J.tail_estimate B G hs hc he hd hd'
  have hx := (gain_increment G J.ht hs hr (show r ≤ r+2*δ by linarith)).1
  linarith only [hg,hx,sq_nonneg δ]

end Timing

end BoundaryControl.Proof.Short
