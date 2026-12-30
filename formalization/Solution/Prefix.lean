module

public import Solution.NegativeShort

/-! Restriction of the continuous Dirichlet equation to a shorter interval, with endpoint derivatives taken in that interval. -/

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


theorem deriv (hx : x ∈ Ioc 0 L) (hf : Smooth L f) (hy : y ∈ Icc 0 x) :
    D x f y = D L f y :=
  derivWithin_subset (Icc_subset_Icc le_rfl hx.2) (uniqueDiffOn_Icc hx.1 _ hy)
    (hf.differentiableOn (by decide) _ ⟨hy.1,hy.2.trans hx.2⟩)

theorem pot (H : Medium L a c h) (hx : x ∈ Ioc 0 L) (hy : y ∈ Icc 0 x) :
    Q x a c h y = Q L a c h y := by
  have he := deriv hx (H.ha.of_le (by simp)) hy
  unfold D at he
  rw [Q,Q,W,W,he]

theorem restrict (H : Medium L a c h) (hx : x ∈ Ioc 0 L) : Medium x a c h :=
  ⟨hx.1,H.ha.mono (Icc_subset_Icc le_rfl hx.2),H.hc.mono (Icc_subset_Icc le_rfl hx.2),H.hh⟩

theorem gapped (G : Gapped L a c h) (hh : h*G.B.N ≤ Band.gap L a 0)
    (hx : x ∈ Ioc 0 L) : Nonempty (Gapped x a c h) := by
  have H := restrict G.H hx
  have hm : m L a ≤ m x a := by
    obtain ⟨y,hy,he⟩ := m_attained hx.1 H.ha.continuousOn
    exact (m_le G.B.ha.continuousOn ⟨hy.1,hy.2.trans hx.2⟩).trans_eq he
  obtain ⟨B⟩ := exists_band hx.1 H.ha H.hc (δ := 0) (by linarith [G.B.m_pos])
  refine ⟨B,G.hh,fun y hy => ?_⟩
  have hv := m_le H.ha.continuousOn hy
  have hw := (abs_le.mp (G.B.W_bound y ⟨hy.1,hy.2.trans hx.2⟩)).1
  rw [pot G.H hx hy,Q]
  unfold Band.gap at *
  linarith only [hm,hv,hh,mul_le_mul_of_nonneg_left hw G.hh.le]

theorem det (H : Medium L a c h) (Hx : Medium x a c h) (hl : x ≤ L) (z : ℂ) :
    H.Y z x = Hx.det z := by
  have hx : x ∈ Ioc 0 L := ⟨Hx.hL,hl⟩
  have hs : System x h (Q x a c h) z (H.Y z) (H.U z) := by
    have hr := H.system z
    have hi : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc le_rfl hl
    have hu : Ioo 0 x ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl hl
    refine ⟨hr.fc.mono hi,hr.gc.mono hi,fun _ ht => hr.df _ (hu ht),fun t ht => ?_⟩
    rw [pot H hx (Ioo_subset_Icc_self ht)]
    exact hr.dg t (hu ht)
  have he := (hs.sub_mul (Hx.system z) 1).zero Hx.hL Hx.hh Hx.cont
    (by simp [H.Y_zero,Hx.Y_zero]) (by simp [H.U_zero,Hx.U_zero]) (right_mem_Icc.mpr Hx.hL.le)
  exact sub_eq_zero.mp (by simpa [Medium.det] using he.1)

end Prefix

end BoundaryControl.Proof.Short
