module

public import Solution.LateMirror

/-! Solving for the correction which cancels every reflected pole. The index set and its gaps are arbitrary. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


open scoped Classical

def pad (S : Finset ι) (f : S → ℝ) (i : ι) : ℝ :=
  if h : i ∈ S then f ⟨i,h⟩ else 0

def balanceMap (S : Finset ι) (w : ι → ℝ) (h T : ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f i := balance S w h T (pad S f) i
  map_add' f g := by
    have he (i : ι) : pad S (f+g) i = pad S f i + pad S g i := by
      by_cases hi : i ∈ S <;> simp [pad,hi]
    funext i
    simp only [balance,he,reflectPacket,packet,add_smul,Finset.sum_add_distrib,inner_add_left,
      Pi.add_apply,mul_add]
    ring
  map_smul' r f := by
    have he (i : ι) : pad S (r • f) i = r * pad S f i := by
      by_cases hi : i ∈ S <;> simp [pad,hi]
    funext i
    simp only [balance,he,reflectPacket,packet,mul_smul,← Finset.smul_sum,
      real_inner_smul_left,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem Clearance.solve (M : Clearance S w h T d γ) (hf : lateFactor h d γ ≤ 1/2) :
    ∃ b : ι → ℝ, (∀ i ∈ S, balance S w h T b i = -Real.exp (-w i*T/h)) ∧
      ‖packet S w h b‖ ≤ 2 * lateFactor h d γ := by
  have hinj : Function.Injective (balanceMap S w h T) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have he := balance_bound (s := 0) (b := pad S x) M hf (by
      intro i hi
      simpa using (show balance S w h T (pad S x) i = 0 from congrFun hx ⟨i,hi⟩))
    simp only [abs_zero,mul_zero,zero_mul,norm_le_zero_iff] at he
    funext i
    simpa [pad,i.property] using packet_ext M.pos M.inj M.hh he i.property
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hinj (fun i => -Real.exp (-w i*T/h))
  have he (i : ι) (hi : i ∈ S) : balance S w h T (pad S x) i = -Real.exp (-w i*T/h) :=
    congrFun hx ⟨i,hi⟩
  refine ⟨pad S x,he,?_⟩
  simpa using balance_bound (s := 1) (b := pad S x) M hf (by simpa using he)

end BoundaryControl.Proof.Short
