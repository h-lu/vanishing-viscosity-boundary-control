module

public import Solution.WaveTrace

/-! Bounds independent of finite windows for the Poisson-weighted far levels. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Wave

open Spectrum Turning Short Complex
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k d ρ : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {F G : ℝ → ℂ} {ζ : ℂ}


theorem patch_stress (B : Band L a c 0) (J : Patch L a c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Level L a c h,
      0 ≤ stress J.l J.r J.y i ∧ stress J.l J.r J.y i ≤ C*i.energy ∧
        (h*D L i.φ J.y)^2 ≤ C*i.energy+(V a J.y+B.N)*i.φ J.y^2 := by
  obtain ⟨M,hM,hm⟩ := Q_deriv_bound B
  refine ⟨Band.stressFactor L a M,B.stressFactor_pos hM.le,?_⟩
  filter_upwards [gapped_eventually B,Ioc_mem_nhdsGT zero_lt_one,
    J.zone_eventually.filter_mono nhdsWithin_le_nhds] with h hg hh hj i
  obtain ⟨G⟩ := hg
  have ht := Ioo_subset_Icc_self J.y_mem
  have he := G.positive i
  have hu := G.stress hM.le (hm _ hh.1 hh.2) i ht
  have hq : Q L a c h J.y ≤ V a J.y+B.N :=
    add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (B.W_bound _ ht)) hh.1.le).trans
      (mul_le_of_le_one_left B.npos.le hh.2))
  have hv : 0 ≤ stress J.l J.r J.y i ∧ stress J.l J.r J.y i ≤ Band.stressFactor L a M * i.energy := by
    rw [stress]
    split_ifs with hi
    · exact ⟨J.stress_nonnegative (sub_nonneg.mp (J.kp.trans (J.bounds (hj _ hi)).1).le),hu⟩
    exact ⟨le_rfl,(mul_pos (B.stressFactor_pos hM.le) he).le⟩
  refine ⟨hv.1,hv.2,?_⟩
  unfold Level.stress at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hq (sq_nonneg (i.φ J.y)),
    mul_nonneg he.le (sq_nonneg (i.φ J.y))]

theorem trace_envelope (B : Band L a c 0) (J : Patch L a c) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ i : Level L a c h, ∀ k ρ : ℝ, 0 ≤ k → k ≤ K → |ρ| ≤ 1 →
        |stress J.l J.r J.y i-intensity J.y ρ k i| ≤ C*i.energy*(1+i.φ J.y^2) := by
  obtain ⟨C,hC,h⟩ := patch_stress B J
  have hV : 0 ≤ V a J.y+B.N := add_nonneg (sq_nonneg _) B.npos.le
  have hp := B.gap_pos
  refine ⟨3*C+(2*(V a J.y+B.N)+2+K^2)*(Band.gap L a 0)⁻¹,by positivity,?_⟩
  filter_upwards [h,gapped_eventually B] with h hu hg i k ρ hk hK hr
  obtain ⟨h₁,h₂,h₃⟩ := hu i
  exact far_size (hg.some.positive i) hC (inv_nonneg.mpr hp.le)
    ((inv_mul_cancel₀ hp.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hg.some.energy i) (inv_nonneg.mpr hp.le)))
      hk hK hr ((abs_of_nonneg h₁).trans_le h₂) h₃ hV rfl

theorem poisson_far {W C : ℝ} (hh : 0 < h) (he : 0 < η) (hd : 0 < δ)
    (hE : 0 < i.energy) (hs : s ≤ R) (hr : 0 ≤ R) (hf : δ ≤ |i.energy-s|)
    (hw : |W| ≤ C*i.energy*(1+i.φ y^2)) :
    h*poisson η (i.energy-s)* |W| ≤
      η*(1+R/δ)^2*C*reserve y i := by
  have hm : i.energy ≤ (1+R/δ)* |i.energy-s| := by
    linarith only [hs,le_abs_self (i.energy-s),mul_le_mul_of_nonneg_left hf
      (div_nonneg hr hd.le),div_mul_cancel₀ R hd.ne']
  have hx : poisson η (i.energy-s) ≤ η*(1+R/δ)^2/i.energy^2 := by
    have hb := pow_le_pow_left₀ hE.le hm 2
    rw [mul_pow,sq_abs] at hb
    rw [poisson,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc η]
    apply mul_le_mul_of_nonneg_left _ he.le
    exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg η)) (sq_nonneg _))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hx hh.le) hw
    (abs_nonneg _) (by positivity)).trans_eq
  unfold reserve
  field_simp

end BoundaryControl.Proof.Endpoint.Wave
