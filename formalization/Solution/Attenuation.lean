module

public import Solution.BarrierSpeed

/-! Uniform exponential attenuation of the squared right trace. The energy is shifted only in the action. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


variable {K M δ : ℝ}

private theorem square_growth {s t α β y : ℝ} (hn : s ≠ 0)
    (hg : Real.exp (α-β) ≤ s⁻¹*t) (ht : t^2 ≤ y) :
    s^2 ≤ Real.exp (2*β)*y*Real.exp (-2*α) := by
  have hr := pow_le_pow_left₀ (Real.exp_pos _).le hg 2
  rw [mul_pow,inv_pow,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_ne_zero hn),
    sq (Real.exp _),← Real.exp_add] at hr
  rw [mul_right_comm,← Real.exp_add,show 2*β+-2*α = -((α-β)+(α-β)) by ring,
    Real.exp_neg,inv_mul_eq_div,le_div_iff₀' (Real.exp_pos _)]
  exact hr.trans ht

namespace Band

variable (B : Band L a c 0)

def attenuationFactor (δ M K : ℝ) :=
  Real.exp (2*(L*B.barrierLoss δ))*B.fluxFactor M K

theorem attenuationFactor_pos (δ : ℝ) (hm : 0 ≤ M) (K : ℝ) :
    0 < B.attenuationFactor δ M K :=
  mul_pos (Real.exp_pos _) (B.fluxFactor_pos hm K)

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


theorem flux_comparison (hd : 0 < δ) (hs : h*G.B.N ≤ δ)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ K) (i : Level L a c h) :
    ∃ x ∈ Icc 0 L, ∃ k : ℝ, k^2 ≤ K^2 ∧
      Real.exp (d L a (i.energy+2*δ)/h - L*G.B.barrierLoss δ) ≤
        i.rightFlux⁻¹ * (h * D L i.φ x - k * i.φ x) := by
  have ha := G.B.ha.continuousOn
  have he := G.energy_shift i (show h*G.B.N ≤ 2*δ by linarith)
  let b := lastAllowed L a (i.energy+2*δ)
  have hx : b ∈ Icc 0 L := (allowed_greatest G.B.hL ha he).1.1
  rcases hx.2.eq_or_lt with hb|hb
  · refine ⟨L,right_mem_Icc.mpr G.B.hL.le,0,by simpa using sq_nonneg K,?_⟩
    unfold d
    rw [show lastAllowed L a (i.energy+2*δ) = L from hb,intervalIntegral.integral_same,
      zero_div,zero_mul,sub_zero,← Level.rightFlux,inv_mul_cancel₀ (G.right_ne i)]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (mul_pos G.B.hL (G.B.barrierLoss_pos hd)).le)
  have hr' : i.energy+2*δ ≤ V a L := by
    by_contra! h
    exact hb.ne (full_allowed G.B.hL ha h.le)
  refine ⟨b,hx,barrierSpeed L a i.energy δ (L-b),?_,
    G.through_barrier hd hs i ⟨he,hr'⟩ rfl hb⟩
  have hv : V a b = i.energy+2*δ := edge_eq G.B.hL ha ⟨he,hr'⟩
  rw [barrierSpeed,sub_sub_cancel,Real.sq_sqrt (by linarith)]
  have hv' : V a b ≤ K^2 := pow_le_pow_left₀ (p_nonneg _ _) (hr _ hx) 2
  linarith [G.positive i]

theorem flux_decay (hh : h ≤ 1) (hd : 0 < δ) (hs : h*G.B.N ≤ δ) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ K) (i : Level L a c h) :
    i.rightFlux^2 ≤ G.B.attenuationFactor δ M K * (i.energy/h) *
      Real.exp (-2*d L a (i.energy+2*δ)/h) := by
  obtain ⟨x,hx,k,hk,hg⟩ := G.flux_comparison hd hs hr i
  rw [Band.attenuationFactor,mul_assoc (Real.exp _) _ (i.energy/h),mul_div_assoc]
  exact square_growth (G.right_ne i) hg (G.point_flux hh hm hb hr hk i hx)

end Gapped

end BoundaryControl.Proof.Spectrum
