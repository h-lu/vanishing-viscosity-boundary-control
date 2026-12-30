module

public import Solution.CrossingIdentity
public import Solution.Negative

/-! The connection identity for the actual right derivative of a normalized mode. -/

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


def barrier (L y : ℝ) (q : ℝ → ℝ) (E : ℝ) := ∫ x in y..L, Real.sqrt (q x-E)

def PotentialCrossing (M L y b h : ℝ) (q w : ℝ → ℝ) (E : ℝ) :=
  Crossing M L y b h (fun x => q x-E) w

theorem barrier_eq (C : PotentialCrossing M L y b h q w E) :
    barrier L y q E = ∫ x in b..L, Real.sqrt (q x-E) := by
  have hj := C.qc.sqrt
  have ha := (hj.mono (Icc_subset_Icc_right C.rb.le)).intervalIntegrable_of_Icc (μ := volume)
    C.lb.le
  have hb := (hj.mono (Icc_subset_Icc_left C.lb.le)).intervalIntegrable_of_Icc (μ := volume)
    C.rb.le
  have hz : (∫ x in y..b, Real.sqrt (q x-E)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    rw [uIoc_of_le C.lb.le]
    filter_upwards with x hx
    apply Real.sqrt_eq_zero_of_nonpos
    rcases hx.2.eq_or_lt with he|he
    · rw [he]; exact C.zero.le
    exact nonpos_of_mul_nonneg_right
      (C.sign x ⟨hx.1.le,hx.2.trans C.rb.le⟩) (sub_neg.mpr he)
  rw [barrier,← intervalIntegral.integral_add_adjacent_intervals ha hb,hz,zero_add]

def Regular (M L y b h : ℝ) (a c : ℝ → ℝ) (E : ℝ) :=
  PotentialCrossing M L y b h (Q L a c h) (D L (Q L a c h)) E

theorem mode_pair (G : Gapped L a c h) (hy : 0 ≤ y)
    (C : Regular M L y b h a c i.energy) :
    DirichletPair L y b h (fun t => Q L a c h t-i.energy) i.φ (fun t => h*D L i.φ t) := by
  let W := i.flow G.H
  have hb := hy.trans C.lb.le
  have hs := ((W.rev.scale (i.rightFlux⁻¹)).mono (sub_le_self L hb))
  have h₁ : i.rightFlux⁻¹ * -i.φ (L-0) = 0 := by rw [sub_zero,i.right,neg_zero,mul_zero]
  have h₂ : i.rightFlux⁻¹ * (h*D L i.φ (L-0)) = 1 := by
    rw [sub_zero,← Level.rightFlux,inv_mul_cancel₀ (G.right_ne _)]
  have hq (t : ℝ) (ht : t ∈ Icc 0 (L-b)) : 0 ≤ Q L a c h (L-t)-i.energy := by
    have hj := reverse_tail _ ht
    rcases hj.1.eq_or_lt with he|he
    · rw [← he]; exact C.zero.ge
    exact nonneg_of_mul_nonneg_right (C.sign _ ⟨C.lb.le.trans hj.1,hj.2⟩) (sub_pos.mpr he)
  have he (t : ℝ) (ht : t ∈ Icc b L) : L-t ∈ Icc 0 (L-b) :=
    ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 _⟩
  refine ⟨W.uc.mono (Icc_subset_Icc_left hy),W.vc.mono (Icc_subset_Icc_left hy),
    fun _ ht => W.du _ (Ioo_subset_Ioo_left hy ht),fun _ ht => W.dv _ (Ioo_subset_Ioo_left hy ht),
    i.right,G.right_ne _,?_,?_⟩
  · intro t ht
    simpa only [sub_sub_cancel,Level.rightFlux] using hs.nonneg G.hh h₁ h₂ hq (he _ ht)
  intro t ht
  simpa only [sub_sub_cancel,Level.rightFlux] using (hs.positive G.hh h₁ h₂ hq (he _ ht)).le


def adjusted (L : ℝ) (a : ℝ → ℝ) (E : ℝ) := P L a + A L a E - starTime L a * E

def charge (i : Level L a c h) :=
  i.rightFlux^2*Real.exp (adjusted L a i.energy/h)

def weighted (i : Level L a c h) := h*charge i

def ratio (L h y : ℝ) (a c : ℝ → ℝ) (E : ℝ) :=
  Real.sqrt (Q L a c h L-E) / Real.sqrt (E-Q L a c h y)

def multiplier (L h y : ℝ) (a c : ℝ → ℝ) (E : ℝ) :=
  ratio L h y a c E * Real.exp ((adjusted L a E - 2*barrier L y (Q L a c h) E)/h)

def Long (R L y b h : ℝ) (w : ℝ → ℝ) : Prop :=
  R^3*h^2 ≤ (L-b)^3*w b ∧ R^3*h^2 ≤ (b-y)^3*w b

theorem flux_connection (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ {L h y b : ℝ} {a c : ℝ → ℝ} (_G : Gapped L a c h) (i : Level L a c h),
      0 ≤ y → Regular M L y b h a c i.energy → Long R L y b h (D L (Q L a c h)) →
      ∃ z : ℝ, |z-K| < ε ∧ z*charge i = i.stress y * multiplier L h y a c i.energy := by
  obtain ⟨K,hK,ht⟩ := connection_uniform M
  refine ⟨K,hK,fun ε he => ?_⟩
  obtain ⟨R,hR,hr⟩ := ht ε he
  refine ⟨R,hR,?_⟩
  intro L h y b a c G i hy C hl
  have H := mode_pair G hy C
  refine ⟨_,hr C H hl.1 hl.2,?_⟩
  have hq := Crossing.identity C H
  rw [← Level.rightFlux,← barrier_eq C,neg_sub,← Level.stress,← ratio] at hq
  rw [multiplier,← mul_assoc,← hq,mul_assoc,charge]
  congr 1
  rw [mul_assoc,← Real.exp_add,← add_div,add_sub_cancel]

end BoundaryControl.Proof.Endpoint
