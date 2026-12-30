module

public import Solution.PatchConnection
public import Solution.Stages

/-! Parseval for one-sided tests with a possible jump at an interior point. -/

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


theorem restrict_cut (hy : y ∈ Icc 0 L) :
    (dx L).restrict (Ioi y) = volume.restrict (Ioo y L) := by
  rw [dx,Measure.restrict_restrict measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hy.1.trans_lt h.1,h.2⟩⟩

def coefficient (y : ℝ) (i : Level L a c h) (F : ℝ → ℂ) :=
  ∫ x in y..L, (i.φ x : ℂ)*F x

theorem parseval_real (H : Medium L a c h) (hy : y ∈ Icc 0 L)
    (hu : ContinuousOn u (Icc 0 L)) :
    HasSum (fun i : Level L a c h => (∫ x in y..L, i.φ x*u x)^2)
      (∫ x in y..L, u x^2) := by
  let v := (Ioi y).indicator u
  have hv : MemLp v 2 (dx L) := (memLp_dx hu).indicator measurableSet_Ioi.nullMeasurableSet
  let f := hv.toLp _
  have hf : f =ᵐ[dx L] v := hv.coeFn_toLp
  have he (i : Level L a c h) : inner ℝ i.data f = ∫ x in y..L, i.φ x*u x := by
    rw [pairing i.data f hf,intervalIntegral.integral_of_le hy.2,integral_Ioc_eq_integral_Ioo,
      ← restrict_cut hy,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [i.data_ae] with x hx
    rw [hx]
    by_cases ht : x ∈ Ioi y <;> simp [v,ht]
  have hn : ‖f‖^2 = ∫ x in y..L, u x^2 := by
    rw [norm_square _ hf,intervalIntegral.integral_of_le hy.2,integral_Ioc_eq_integral_Ioo,
      ← restrict_cut hy,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases ht : x ∈ Ioi y <;> simp [v,ht]
  have hs := H.basis.hasSum_inner_mul_inner f f
  rw [H.basis_data,real_inner_self_eq_norm_sq,hn] at hs
  simpa only [real_inner_comm _ f,he,sq] using hs


theorem norm_pair (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem parseval (H : Medium L a c h) (hy : y ∈ Icc 0 L)
    (hf : ContinuousOn F (Icc 0 L)) :
    HasSum (fun i : Level L a c h => ‖coefficient y i F‖^2)
      (∫ x in y..L, ‖F x‖^2) := by
  have hr := continuous_re.comp_continuousOn hf
  have hi := continuous_im.comp_continuousOn hf
  have he (i : Level L a c h) : ‖coefficient y i F‖^2 =
      (∫ x in y..L, i.φ x*(F x).re)^2+(∫ x in y..L, i.φ x*(F x).im)^2 := by
    have hh : IntegrableOn (fun x => (i.φ x : ℂ)*F x) (Ioc y L) volume :=
      (((continuous_ofReal.comp_continuousOn i.cont).mul hf).mono
        (Icc_subset_Icc_left hy.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [coefficient,norm_pair,intervalIntegral.integral_of_le hy.2,
      intervalIntegral.integral_of_le hy.2,intervalIntegral.integral_of_le hy.2]
    have h₁ : (∫ x in Ioc y L, ((i.φ x : ℂ)*F x).re) =
        (∫ x in Ioc y L, (i.φ x : ℂ)*F x).re := integral_re hh
    have h₂ : (∫ x in Ioc y L, ((i.φ x : ℂ)*F x).im) =
        (∫ x in Ioc y L, (i.φ x : ℂ)*F x).im := integral_im hh
    rw [← h₁,← h₂]
    simp
  simp_rw [he,norm_pair]
  rw [intervalIntegral.integral_add (f := fun x => (F x).re^2) (g := fun x => (F x).im^2)
    (((hr.pow 2).mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)
    (((hi.pow 2).mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)]
  exact (parseval_real H hy hr).add (parseval_real H hy hi)

end BoundaryControl.Proof.Endpoint.Wave
