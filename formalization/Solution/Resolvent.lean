module

public import Solution.GreenOperator

/-! Resolvent of the shifted Dirichlet operator via the Fredholm alternative. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Dirichlet

variable {L : ℝ} {w : ℝ → ℝ}

theorem multMem (hw : ContinuousOn w (Icc 0 L)) (f : Data L) :
    MemLp (fun x => w x * f x) 2 (dx L) := by
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine (Lp.memLp f).of_le_mul (c := N)
    ((integrable_dx hw).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards [ae_Icc L] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hN x hx) (norm_nonneg _)

def multLin (hw : ContinuousOn w (Icc 0 L)) : Data L →ₗ[ℝ] Data L where
  toFun f := (multMem hw f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(multMem hw (f+g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((multMem hw f).toLp _) ((multMem hw g).toLp _),
      (multMem hw f).coeFn_toLp, (multMem hw g).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,mul_add]
  map_smul' s f := by
    apply Lp.ext
    filter_upwards [(multMem hw (s • f)).coeFn_toLp, Lp.coeFn_smul s f,
      Lp.coeFn_smul s ((multMem hw f).toLp _), (multMem hw f).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,RingHom.id_apply,h₃,Pi.smul_apply,Pi.smul_apply,h₄,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

def mult (hw : ContinuousOn w (Icc 0 L)) : Data L →L[ℝ] Data L :=
  (multLin hw).mkContinuousOfExistsBound (by
    obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    refine ⟨N,fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
    filter_upwards [ae_Icc L, (multMem hw f).coeFn_toLp] with x hx he
    change ‖((multMem hw f).toLp _ : Data L) x‖ ≤ _
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_right (hN x hx) (norm_nonneg _))

theorem mult_ae (hw : ContinuousOn w (Icc 0 L)) (f : Data L) :
    mult hw f =ᵐ[dx L] fun x => w x * f x := (multMem hw f).coeFn_toLp

theorem mult_symmetric (hw : ContinuousOn w (Icc 0 L)) (f g : Data L) :
    inner ℝ (mult hw f) g = inner ℝ f (mult hw g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae hw f, mult_ae hw g] with x hf hg
  rw [Real.inner_apply,Real.inner_apply,hf,hg]
  ring

theorem mult_ge (hw : ContinuousOn w (Icc 0 L)) (hp : ∀ x ∈ Icc 0 L, 1 ≤ w x)
    (f : Data L) : ‖f‖^2 ≤ inner ℝ f (mult hw f) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [ae_Icc L, mult_ae hw f] with x hx hf
  rw [Real.inner_apply,Real.inner_apply,hf, mul_left_comm]
  exact le_mul_of_one_le_left (mul_self_nonneg _) (hp x hx)

structure Potential (L : ℝ) where
  hL : 0 < L
  w : ℝ → ℝ
  cont : ContinuousOn w (Icc 0 L)
  positive : ∀ x ∈ Icc 0 L, 1 ≤ w x

namespace Potential

variable (W : Potential L)

def pert : Data L →L[ℝ] Data L := (mult W.cont).comp (green W.hL)

theorem unit : IsUnit (1 + W.pert) := by
  have hcp : IsCompactOperator W.pert := (green_compact W.hL).clm_comp (mult W.cont)
  rcases hcp.hasEigenvalue_or_mem_resolventSet (by norm_num : (-1:ℝ) ≠ 0) with he|hr
  · obtain ⟨f,hf⟩ := he.exists_hasEigenvector
    have hn := hf.apply_eq_smul
    change mult W.cont (green W.hL f) = (-1 : ℝ) • f at hn
    have hge := mult_ge W.cont W.positive (green W.hL f)
    rw [hn,neg_one_smul,inner_neg_right] at hge
    have hz : ‖green W.hL f‖ = 0 := by nlinarith [green_nonneg W.hL f]
    exact (hf.2 (green_injective W.hL ((norm_eq_zero.mp hz).trans
      (map_zero (green W.hL)).symm))).elim
  · rw [spectrum.mem_resolventSet_iff,map_neg,map_one,neg_sub_left,
      IsUnit.neg_iff] at hr
    rwa [add_comm]

def pre : Data L →L[ℝ] Data L := W.unit.unit⁻¹.val

def R : Data L →L[ℝ] Data L := (green W.hL).comp W.pre

theorem split (f : Data L) : W.pre f + mult W.cont (W.R f) = f :=
  DFunLike.congr_fun W.unit.mul_val_inv f

theorem pre_add (f : Data L) : W.pre (f + mult W.cont (green W.hL f)) = f :=
  DFunLike.congr_fun W.unit.val_inv_mul f

theorem compact : IsCompactOperator W.R := (green_compact W.hL).comp_clm W.pre

theorem injective : Function.Injective W.R := by
  intro f g he
  have eq : W.pre f = W.pre g := green_injective W.hL he
  exact (W.split f).symm.trans (by rw [eq,he,W.split])

theorem symmetric : W.R.toLinearMap.IsSymmetric := by
  intro f g
  change inner ℝ (W.R f) g = inner ℝ f (W.R g)
  calc
    _ = inner ℝ (W.R f) (W.pre g + mult W.cont (W.R g)) := by rw [W.split]
    _ = inner ℝ (W.pre f + mult W.cont (W.R f)) (W.R g) := by
      rw [inner_add_right, inner_add_left, mult_symmetric]
      exact congrArg (· + _) (green_symmetric W.hL _ _)
    _ = _ := by rw [W.split]

end Potential
end BoundaryControl.Proof.Dirichlet
