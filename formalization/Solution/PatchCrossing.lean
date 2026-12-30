module

public import Solution.CrossingBounds

/-! Uniform access to the two turning tails at all energies in the closed patch. -/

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

variable (B : Band L a c 0)
include B


theorem regular_fixed (hh : 0 < h) (hp : (h,E) ∈ J.U)
    (hn : 0 < N) (ha : ∀ x ∈ Icc 0 L,
      |D L (Q L a c h) x| ≤ N ∧ |D L (D L (Q L a c h)) x| ≤ N)
    (hM : 1 ≤ M) (h₁ : N ≤ M*J.k) (h₂ : N*L ≤ M*J.k) :
    ∃ b : ℝ, Regular M L J.y b h a c E ∧ J.k/N ≤ L-b ∧ J.k/N ≤ b-J.y ∧
      J.k ≤ D L (Q L a c h) b := by
  obtain ⟨b,hb,he,hd⟩ := J.branch B hp
  obtain ⟨hl,hs,hr⟩ := J.bounds hp
  have ht := Ioo_subset_Icc_self hb
  have hk := (hs b ht).le
  have hm := zero_lt_one.trans_le hM
  have hn' := h₁.trans (mul_le_mul_of_nonneg_left hk hm.le)
  have hj := ha b (J.yz_sub ht)
  have hb' := (le_abs_self _).trans hj.1
  have hz := hb.2.trans J.hz
  refine ⟨b,regular_of_bounds B hh hM J.hy.le ⟨hb.1,hz⟩ he (J.kp.trans_le hk)
    ?_ ?_ ?_ ?_,?_,?_,hk⟩
  · intro t ht
    exact (mul_le_mul (ha _ (Icc_subset_Icc_left J.hy.le ht)).2 (sub_le_self _ J.hy.le)
      (sub_nonneg.mpr J.y_mem.2.le) hn.le).trans
      (h₂.trans (mul_le_mul_of_nonneg_left hk hm.le))
  · exact fun _ h => (ha _ (Icc_subset_Icc_left J.hy.le h)).1.trans hn'
  · intro t ht
    rcases le_total t J.z with h|h
    · obtain ⟨d,hd',hq,_⟩ := hd t ⟨ht.1,h⟩
      rw [hq,abs_mul,abs_of_pos (J.kp.trans hd'),← mul_assoc,mul_comm |t-b|]
      exact mul_le_mul_of_nonneg_right (hb'.trans (h₁.trans
        (mul_le_mul_of_nonneg_left hd'.le hm.le))) (abs_nonneg _)
    have hg : |t-b| ≤ L := by
      rw [abs_le]
      constructor <;> linarith [J.hy,ht.1,ht.2,hb.1]
    exact (mul_le_mul hg hb' (J.kp.le.trans hk) B.hL.le).trans
      ((mul_comm L N).trans_le (h₂.trans (mul_le_mul_of_nonneg_left
        ((hr t ⟨h,ht.2⟩).le.trans (le_abs_self _)) hm.le)))
  · intro t ht
    rcases le_total t J.z with h|h
    · obtain ⟨d,hd',hq,_⟩ := hd t ⟨ht.1,h⟩
      rw [hq,mul_left_comm,← sq]
      exact mul_nonneg (J.kp.trans hd').le (sq_nonneg _)
    exact mul_nonneg (sub_nonneg.mpr (hb.2.le.trans h))
      (J.kp.trans (hr _ ⟨h,ht.2⟩)).le
  · obtain ⟨d,_,hq,t,ht,rfl⟩ := hd J.z (right_mem_Icc.mpr J.yz.le)
    rw [div_le_iff₀ hn,mul_comm _ N]
    apply (hr _ (left_mem_Icc.mpr J.hz.le)).le.trans
    rw [hq]
    exact mul_le_mul ((le_abs_self _).trans (ha _ (J.yz_sub ht)).1)
      (sub_le_sub_right J.hz.le b) (sub_nonneg.mpr hb.2.le) hn.le
  · obtain ⟨d,_,hq,t,ht,rfl⟩ := hd J.y (left_mem_Icc.mpr J.yz.le)
    rw [div_le_iff₀ hn,mul_comm _ N]
    apply hl.le.trans
    have hy := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (ha _ (J.yz_sub ht)).1)
      (sub_nonneg.mpr hb.1.le)
    linarith only [hy,hq]

theorem regular :
    ∃ M : ℝ, ∀ R : ℝ, 0 < R → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∈ Icc J.l J.r,
      ∃ b, Regular M L J.y b h a c E ∧ Long R L J.y b h (D L (Q L a c h)) := by
  obtain ⟨N,hN,ha⟩ := q_bounds B
  have hn := zero_lt_one.trans_le hN
  have hk := J.kp
  obtain ⟨M,hM,h₁,h₂⟩ := major_factor B.hL hk hn
  refine ⟨M,fun R _ => ?_⟩
  have he : ∀ᶠ h in 𝓝 (0:ℝ), R^3*h^2 < (J.k/N)^3*J.k :=
    (continuous_const.mul (continuous_id.pow 2)).continuousAt.tendsto.eventually_lt_const
      (by simp; positivity)
  filter_upwards [self_mem_nhdsWithin,J.zone_eventually.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one]
    with h (hh : 0 < h) hp hs ht E hE
  obtain ⟨b,hb,h₃,h₄,h₅⟩ := J.regular_fixed B hh (hp E hE) hn (ha h hh ht.2) hM h₁ h₂
  have hj (x : ℝ) (hx : J.k/N ≤ x) : R^3*h^2 ≤ x^3 * D L (Q L a c h) b :=
    hs.le.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hx 3) h₅ hk.le
      (pow_nonneg ((div_pos hk hn).le.trans hx) _))
  exact ⟨b,hb,hj _ h₃,hj _ h₄⟩

end Patch

end BoundaryControl.Proof.Endpoint
