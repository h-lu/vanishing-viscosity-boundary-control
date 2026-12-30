module

public import Solution.PatchWeights

/-! On a closed patch the critical weight is uniformly approximated by the allowed stress times a positive continuous density and a contact weight. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint

open Spectrum Turning
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

namespace Patch

variable (J : Patch L a c)


theorem stress_nonnegative (hy : Q L a c h J.y ≤ i.energy) : 0 ≤ i.stress J.y :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg _))

variable (B : Band L a c 0)
include B


theorem stress_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ i : Level L a c h, i.energy ∈ Icc J.l J.r → |i.stress J.y| ≤ M := by
  obtain ⟨N,hN,hb⟩ := Q_deriv_bound B
  have hr := J.pos B (right_mem_Icc.mpr (sub_pos.mp J.gap).le)
  refine ⟨2*J.r/L+2*N,add_pos (div_pos (by positivity) B.hL) (by positivity),?_⟩
  filter_upwards [gapped_eventually B,Ioc_mem_nhdsGT zero_lt_one,
    J.zone_eventually.filter_mono nhdsWithin_le_nhds] with h hg hh hu i hi
  have hz := J.stress_nonnegative (i := i)
    (sub_nonneg.mp (J.kp.trans (J.bounds (hu _ hi)).1).le)
  rw [abs_of_nonneg hz]
  exact (i.stress_upper hg.some hN.le (hb h hh.1 hh.2) (Ioo_subset_Icc_self J.y_mem)).trans
    (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi.2 (by norm_num))
      B.hL.le) le_rfl)

theorem flux_approx :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc J.l J.r) ∧ (∀ E ∈ Icc J.l J.r, 0 < F E) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ),
        ∀ i : Level L a c h, i.energy ∈ Icc J.l J.r →
          |charge i - F i.energy*i.stress J.y*Real.exp (-J.deficit i.energy/h)| ≤ ε := by
  obtain ⟨M,hm⟩ := J.regular B
  obtain ⟨K,hK,ht⟩ := flux_connection M
  obtain ⟨N,hN,hn⟩ := J.stress_bound B
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (J.profile_cont B)
  refine ⟨fun E => J.profile E/K,(J.profile_cont B).div_const _,
    fun _ he => div_pos (J.profile_pos he) hK,fun ε hε => ?_⟩
  have hl : ∀ᶠ δ in 𝓝[>] (0:ℝ), N*(K*δ+δ * |C|) ≤ ε*((K/2)*K) := by
    have hh : Continuous (fun d : ℝ => N*(K*d+d*|C|)) := by fun_prop
    exact hh.continuousWithinAt.tendsto.eventually_le_const (by simp; positivity)
  obtain ⟨δ,⟨hδ,hs⟩,hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 (K/2) from
    Ioc_mem_nhdsGT (half_pos hK)).and hl).exists
  obtain ⟨R,hR,hr⟩ := ht δ hδ
  filter_upwards [gapped_eventually B,hn,hm R hR,J.uniform_multiplier B hδ,self_mem_nhdsWithin]
    with h hg hn hm hl (hh : 0 < h) i hi
  obtain ⟨b,hb,hb'⟩ := hm i.energy hi
  obtain ⟨z,hz,hz'⟩ := hr hg.some i J.hy.le hb hb'
  have hz₁ : K/2 ≤ z := by linarith [(abs_lt.mp hz).1]
  have hz₂ := (half_pos hK).trans_le hz₁
  let U := J.profile i.energy * Real.exp (-J.deficit i.energy/h)
  let V := multiplier L h J.y a c i.energy
  have hu : |U| ≤ |C| := by
    unfold U
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (J.gap_nonneg B hi)) hh.le))).trans ?_
    exact (Real.norm_eq_abs _).symm.trans_le ((hc _ hi).trans (le_abs_self _))
  have he : |K*(V-U)-(z-K)*U| ≤ K*δ+δ * |C| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hK]
    exact add_le_add (mul_le_mul_of_nonneg_left (hl _ hi) hK.le)
      (mul_le_mul hz.le hu (abs_nonneg _) hδ.le)
  rw [← mul_le_mul_iff_left₀ (mul_pos hz₂ hK),← abs_of_pos (mul_pos hz₂ hK),← abs_mul]
  have hq : (charge i - J.profile i.energy/K*i.stress J.y*Real.exp (-J.deficit i.energy/h)) *
      (z*K) = i.stress J.y*(K*(V-U)-(z-K)*U) := by
    unfold V U
    field_simp
    linear_combination K*hz'
  rw [hq,abs_mul,abs_of_pos (mul_pos hz₂ hK)]
  exact (mul_le_mul (hn _ hi) he (abs_nonneg _) hN.le).trans (hd.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz₁ hK.le) hε.le))

end Patch

end BoundaryControl.Proof.Endpoint
