module

public import Solution.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Completeness and Parseval for the normalized real eigenfunctions of the unshifted problem. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E : ℝ} {a c u v : ℝ → ℝ} {z : ℂ}


theorem Level.data_ae (i : Level L a c h) : i.data =ᵐ[dx L] i.φ :=
  (memLp_dx i.cont).coeFn_toLp

theorem Level.orthonormal (H : Medium L a c h) :
    Orthonormal ℝ (Level.data (L := L) (a := a) (c := c) (h := h)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [i.inner]
  by_cases he : i = j
  · simp [he,j.norm]
  · simp [he,i.off j H he]

open Dirichlet in
theorem Level.complete (H : Medium L a c h) :
    (Submodule.span ℝ (Set.range (Level.data (L := L) (a := a) (c := c) (h := h))))ᗮ = ⊥ := by
  obtain ⟨W,σ,hs⟩ := exists_shift H.hL H.ha H.hc H.hh
  apply le_bot_iff.mp
  rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot W.compact W.symmetric]
  apply Submodule.orthogonal_le
  refine iSup_le fun μ f hf => ?_
  have he : W.R f = μ • f := Module.End.mem_eigenspace_iff.mp hf
  by_cases hμ : μ = 0
  · rw [hμ,zero_smul] at he
    rw [W.injective (he.trans (map_zero _).symm)]
    exact Submodule.zero_mem _
  have hm := Potential.eigen_mode hs hμ he
  have hr : W.R f =ᵐ[dx L] solution (W.pre f) := green_ae W.hL _
  have he' : f = μ⁻¹ • W.R f := by rw [he,inv_smul_smul₀ hμ]
  rw [he']
  apply Submodule.smul_mem
  rcases mode_level H.hL hm with hz|⟨i,hi⟩
  · have hz' : W.R f = 0 := by
      apply Lp.ext
      filter_upwards [hr,Lp.coeFn_zero ℝ 2 (dx L),ae_Icc L] with x hx h₁ h₂
      rw [hx,h₁,hz h₂]
    rw [hz']
    exact Submodule.zero_mem _
  rw [hi] at hm
  obtain ⟨r,hr'⟩ := i.simple H hm
  have hv : W.R f = r • i.data := by
    apply Lp.ext
    filter_upwards [hr,Lp.coeFn_smul r i.data,i.data_ae,ae_Icc L] with x hx h₁ h₂ h₃
    rw [hx,h₁,Pi.smul_apply,h₂,hr' h₃]
    rfl
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

def Medium.basis (H : Medium L a c h) : HilbertBasis (Level L a c h) ℝ (Data L) :=
  HilbertBasis.mkOfOrthogonalEqBot (Level.orthonormal H) (Level.complete H)

theorem Medium.basis_data (H : Medium L a c h) : ⇑H.basis = Level.data :=
  HilbertBasis.coe_mkOfOrthogonalEqBot (Level.orthonormal H) (Level.complete H)

theorem Medium.parseval (H : Medium L a c h) (hu : ContinuousOn u (Icc 0 L)) :
    HasSum (fun i : Level L a c h => (pair L i.φ u)^2) (pair L u u) := by
  let f := (memLp_dx hu).toLp _
  have hf : f =ᵐ[dx L] u := (memLp_dx hu).coeFn_toLp
  have he (i : Level L a c h) : inner ℝ i.data f = pair L i.φ u := by
    rw [pairing i.data f hf]
    apply integral_congr_ae
    filter_upwards [i.data_ae] with x hx
    rw [hx]
  have hs := H.basis.hasSum_inner_mul_inner f f
  rw [H.basis_data,real_inner_self_eq_norm_sq,norm_square _ hf] at hs
  simpa only [real_inner_comm _ f,he,pair,sq] using hs

theorem Medium.total (H : Medium L a c h) (hu : ContinuousOn u (Icc 0 L))
    (he : ∀ i : Level L a c h, pair L i.φ u = 0) : EqOn u 0 (Icc 0 L) := by
  have hs := (H.parseval hu).tsum_eq
  simp only [he,zero_pow (by decide : 2 ≠ 0),tsum_zero] at hs
  intro x hx
  by_contra hn
  change u x ≠ 0 at hn
  have hp : 0 < pair L u u := by
    rw [pair,integral_dx H.hL.le]
    exact intervalIntegral.integral_pos H.hL (hu.mul hu) (fun _ _ => mul_self_nonneg _)
      ⟨x,hx,mul_self_pos.mpr hn⟩
  exact hp.ne hs


theorem Medium.total_complex (H : Medium L a c h) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L))
    (he : ∀ i : Level L a c h, (∫ x, (i.φ x:ℂ) * f x ∂dx L) = 0) :
    EqOn f 0 (Icc 0 L) := by
  have he' (A : ℂ →L[ℝ] ℝ) : EqOn (fun x => A (f x)) 0 (Icc 0 L) := by
    apply H.total (A.continuous.comp_continuousOn hf)
    intro i
    have hi : Integrable (fun x => (i.φ x:ℂ)*f x) (dx L) :=
      ((Complex.continuous_ofReal.comp_continuousOn i.cont).mul hf).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [pair,← map_zero A,← he i,← A.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Complex.real_smul,map_smul,smul_eq_mul]
    rfl
  intro x hx
  exact Complex.ext (he' Complex.reCLM hx) (he' Complex.imCLM hx)

theorem Medium.Y_joint (H : Medium L a c h) : Continuous (Function.uncurry H.Y) :=
  ((Volterra.wave_diff H.hL h H.potential).continuous.fst.comp continuous_fst).eval
    ((show Continuous (projIcc 0 L H.hL.le) from continuous_projIcc).comp continuous_snd)

theorem Medium.Y_nontrivial (H : Medium L a c h) (z : ℂ) :
    ¬EqOn (H.Y z) 0 (Icc 0 L) := by
  intro hz
  have he : EqOn (H.U z) 0 (Ioo 0 L) := by
    intro x hx
    have hd := ((H.system z).df _ hx).congr_of_eventuallyEq (f₁ := 0)
      (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using (hz hy).symm)
    have hn : (h:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr H.hh.ne')
    exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const x (0:ℂ)))).resolve_left hn
  have hc := he.of_subset_closure (H.system z).gc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo H.hL.ne])
  exact one_ne_zero ((H.U_zero z).symm.trans (hc (left_mem_Icc.mpr H.hL.le)))

end BoundaryControl.Proof.Spectrum
