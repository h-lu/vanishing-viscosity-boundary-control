module

public import Solution.WingBound
public import Solution.EarlyCost
public import Solution.TransitCost

/-! Identifying every finite list in the terminal test with its exact flux weights. Repeated energies and identically zero entries are allowed. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

open Contour HalfLine

variable {L h T x t d γ : ℝ} {a c : ℝ → ℝ}
variable {u : Modes L a c h} {S : Finset (Level L a c h)} {b : Level L a c h → ℝ}

def Groups (u : Modes L a c h) (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) : Prop :=
  ∀ f : ℝ → ℂ, (∑ j, (↑(h * D L (u.φ j) 0):ℂ) * f (u.E j)) =
    ∑ i ∈ S, (b i:ℂ)*f i.energy

theorem groups_exist (hL : 0 < L) (u : Modes L a c h) :
    ∃ S b, Groups u S b := by
  classical
  let w := fun j (i : Level L a c h) => if u.E j = i.energy then h * D L (u.φ j) 0 else 0
  have hx : ∀ᶠ S : Finset (Level L a c h) in atTop, ∀ j, ∀ f : ℝ → ℂ,
      (↑(h * D L (u.φ j) 0):ℂ)*f (u.E j) = ∑ i ∈ S, (w j i:ℂ)*f i.energy := by
    rw [eventually_all]
    intro j
    rcases mode_level hL (u.mode j) with he|⟨i,he⟩
    · have hz : D L (u.φ j) 0 = 0 := by
        rw [D,derivWithin_congr he (he (left_mem_Icc.mpr hL.le)),derivWithin_zero]
        rfl
      exact Eventually.of_forall fun S f => by simp [w,hz]
    · filter_upwards [eventually_ge_atTop ({i} : Finset (Level L a c h))] with S hS f
      rw [Finset.sum_eq_single_of_mem i (hS (Finset.mem_singleton_self i))]
      · simp [w,he]
      · intro k _ hn
        have hk : u.E j ≠ k.energy := fun e => hn (k.energy_inj i (e.symm.trans he))
        simp [w,hk]
  obtain ⟨S,hs⟩ := hx.exists
  refine ⟨S,fun i => ∑ j, w j i,fun f => ?_⟩
  simp only [hs _ f,Complex.ofReal_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem groups_realized (H : Medium L a c h) (S : Finset (Level L a c h))
    (b : Level L a c h → ℝ) : ∃ u, Groups u S b := by
  let e := S.equivFin.symm
  let i := fun j => (e j).val
  let u : Modes L a c h := ⟨S.card,fun j => (i j).energy,
    fun j x => b (i j) / (i j).flux * (i j).φ x,fun j => mode_scale (i j).mode _⟩
  refine ⟨u,fun f => ?_⟩
  have hj (j : Fin S.card) : h * D L (u.φ j) 0 = b (i j) := by
    change h * derivWithin (fun x => b (i j) / (i j).flux * (i j).φ x) (Icc 0 L) 0 = _
    rw [derivWithin_const_mul_field,mul_left_comm]
    exact div_mul_cancel₀ _ ((i j).flux_ne H)
  refine Eq.trans ?_ ((e.sum_comp (fun j => (b j.val:ℂ)*f j.val.energy)).trans
    (Finset.sum_coe_sort S (fun j => (b j:ℂ)*f j.energy)))
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => (t:ℂ) * f (u.E j)) (hj j)

theorem Groups.out_eq (G : Groups u S b) (t : ℝ) :
    (u.out t:ℂ) = ∑ i ∈ S, (b i:ℂ) * damp (t/h) i.energy := by
  rw [← G (fun E => damp (t/h) E)]
  simp only [Modes.out,flux,Finset.mul_sum,Complex.ofReal_sum,damp_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul,← mul_div_assoc]
  unfold D
  congr 1
  ring

theorem Groups.signal_eq (G : Groups u S b) :
    u.out = signal S Level.energy h b := by
  ext t
  apply Complex.ofReal_injective
  rw [G.out_eq,signal,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [damp_real,Complex.ofReal_mul,← mul_div_assoc]

theorem Groups.state_eq (G : Groups u S b) (H : Medium L a c h)
    (t : ℝ) (hx : x ∈ Icc 0 L) :
    (u.state t x:ℂ) = (↑(Real.exp (-F a x/h)):ℂ) *
      ∑ i ∈ S, (b i:ℂ) * (damp (t/h) i.energy * H.Y i.energy x) := by
  rw [← G (fun E => damp (t/h) E * H.Y E x)]
  simp only [Modes.state,adjoint,Complex.ofReal_mul,Complex.ofReal_sum,damp_real]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(H.mode_eq (u.mode j) hx).1,← mul_div_assoc (-u.E j),Complex.ofReal_mul]
  ring

end BoundaryControl.Proof.Spectrum
