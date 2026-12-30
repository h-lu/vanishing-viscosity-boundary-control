module

public import Solution.Disk

/-! Extracting finitely many determinant zeros and renormalizing on a disk, without any gap condition. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Determinant

open Complex Metric
open scoped ComplexConjugate

variable {L h E R : ℝ} {a c : ℝ → ℝ} {z : ℂ}
  {S : Finset (Level L a c h)} {i : Level L a c h}


def atom (E : ℝ) (z : ℂ) := 1 - z/E
def guardFactor (E R : ℝ) (z : ℂ) := 1 - E*z/(R:ℂ)^2

def poly (S : Finset (Level L a c h)) (z : ℂ) := ∏ i ∈ S, atom i.energy z
def guardProd (S : Finset (Level L a c h)) (R : ℝ) (z : ℂ) :=
  ∏ i ∈ S, guardFactor i.energy R z

theorem atom_eq (he : 0 < E) (z : ℂ) : atom E z = ((E:ℂ)-z)/E := by
  rw [atom,sub_div,div_self (Complex.ofReal_ne_zero.mpr he.ne')]

theorem atom_ne (he : 0 < E) (hz : z ≠ ↑E) : atom E z ≠ 0 := by
  rw [atom_eq he]
  exact div_ne_zero (sub_ne_zero.mpr hz.symm) (Complex.ofReal_ne_zero.mpr he.ne')

theorem guard_ne (he : 0 < E) (her : E < R) (hz : ‖z‖ < R) :
    guardFactor E R z ≠ 0 := by
  have hr := he.trans her
  apply sub_ne_zero.mpr
  intro eq
  have en := congrArg norm eq
  rw [norm_one,norm_div,norm_pow,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos he,
    eq_div_iff (sq_pos_of_pos hr).ne'] at en
  nlinarith [mul_lt_mul_of_pos_left hz he]

theorem guard_le (he : 0 < E) (her : E < R) (hz : ‖z‖ = R) :
    ‖guardFactor E R z‖ ≤ ‖atom E z‖ := by
  have hr := he.trans her
  have eq : guardFactor E R z = -z * conj ((E:ℂ)-z) / (R:ℂ)^2 := by
    have he' : z * conj z = (R:ℂ)^2 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,ofReal_pow]
    rw [guardFactor,map_sub,conj_ofReal,neg_mul,mul_sub,he',neg_sub,mul_comm z,
      sub_div _ _ ((R:ℂ)^2),div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))]
  rw [eq,atom_eq he,norm_div,norm_mul,norm_neg,norm_conj,norm_pow,norm_div,hz,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hr,abs_of_pos he]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right her.le (norm_nonneg ((E:ℂ)-z))]

theorem poly_entire (S : Finset (Level L a c h)) : Differentiable ℂ (poly S) :=
  Differentiable.fun_finsetProd (f := fun i : Level L a c h => atom i.energy)
    fun _ _ => by unfold atom; fun_prop

theorem guard_entire (S : Finset (Level L a c h)) (R : ℝ) :
    Differentiable ℂ (guardProd S R) :=
  Differentiable.fun_finsetProd (f := fun i : Level L a c h => guardFactor i.energy R)
    fun _ _ => by unfold guardFactor; fun_prop

theorem poly_zero (hp : ∀ i : Level L a c h, 0 < i.energy) (hi : i ∈ S) :
    poly S i.energy = 0 :=
  Finset.prod_eq_zero hi (by rw [atom_eq (hp i),sub_self,zero_div])

theorem strip (H : Medium L a c h) (hp : ∀ i : Level L a c h, 0 < i.energy)
    (S : Finset (Level L a c h)) : ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧ ∀ z, H.det z = poly S z * g z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨H.det,H.det_entire,by simp [poly]⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,he⟩ := ih
    have hn : poly S i.energy ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => atom_ne (hp j) fun e =>
        hi (i.energy_inj j (ofReal_injective e) ▸ hj)
    have hv : g i.energy = 0 :=
      (mul_eq_zero.mp ((he _).symm.trans (H.level_zero i))).resolve_left hn
    let f := dslope g (↑i.energy)
    have hf : Differentiable ℂ f := fun w =>
      ((hg.analyticAt w).dslope _).differentiableAt
    refine ⟨fun z => -(i.energy:ℂ)*f z,(differentiable_const _).mul hf,fun z => ?_⟩
    have ht : (z - ↑i.energy)*f z = g z := (sub_smul_dslope g _ _).trans (by rw [hv,sub_zero])
    rw [he,← ht,poly,poly,Finset.prod_insert hi,atom_eq (hp i)]
    have := Complex.ofReal_ne_zero.mpr (hp i).ne'
    field_simp
    ring

theorem strip_ne (H : Medium L a c h) (hp : ∀ i : Level L a c h, 0 < i.energy)
    (hs : ∀ i : Level L a c h, i.energy < R → i ∈ S) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (he : ∀ z, H.det z = poly S z * g z)
    (hz : ‖z‖ < R) : g z ≠ 0 := by
  intro h
  have hd : H.det z = 0 := by rw [he,h,mul_zero]
  obtain ⟨i,rfl⟩ := (H.det_zero_iff _).mp hd
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp i)] at hz
  have hm := ((poly_entire S _).hasDerivAt.mul (hg i.energy).hasDerivAt).deriv
  rw [show (poly S * g) = H.det from funext fun x => (he x).symm,h,poly_zero hp (hs i hz),
    mul_zero,zero_mul,add_zero] at hm
  have hu := H.residue_eq i
  rw [hm,mul_zero] at hu
  exact zero_ne_one hu

end BoundaryControl.Proof.Spectrum.Determinant
