module

public import Solution.Maximum
public import Solution.ModePairs

/-! Classical evolution, comparison in both signs and the actual interior trace of a finite packet. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Parabolic

variable {L T h t x : ℝ} {a c : ℝ → ℝ}

theorem At.sum {ι : Type} [Fintype ι] {u : ι → Field} {d e k : ι → ℝ}
    (H : ∀ i, At (u i) t x (d i) (e i) (k i)) :
    At (fun s y => ∑ i, u i s y) t x (∑ i, d i) (∑ i, e i) (∑ i, k i) := by
  have hn : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℝ (u i t) y :=
    eventually_all.mpr fun i => (H i).near
  have hd (y : ℝ) (hy : ∀ i, DifferentiableAt ℝ (u i t) y) :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hy i).hasDerivAt)
  refine ⟨HasDerivAt.fun_sum (A := fun i s => u i s x) fun i _ => (H i).dt,
    HasDerivAt.fun_sum (A := fun i => u i t) fun i _ => (H i).dx, ?_,?_⟩
  · apply (HasDerivAt.fun_sum (A := fun i => deriv (u i t))
      (fun i _ => (H i).dxx)).congr_of_eventuallyEq
    exact hn.mono fun y hy => (hd y hy).deriv
  · exact hn.mono fun y hy => (hd y hy).differentiableAt

def single (a : ℝ → ℝ) (h E : ℝ) (φ : ℝ → ℝ) : Field :=
  fun t x => Real.exp (-E*t/h) * modeState a h φ x

theorem single_pde {φ : ℝ → ℝ} {E : ℝ} (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hh : 0 < h) (hm : Mode L a c h E φ) (t : ℝ) (hx : x ∈ Ioo 0 L) :
    ∃ d e k, At (single a h E φ) t x d e k ∧
      d - h*k - a x * e - lower L a c x * single a h E φ t x = 0 := by
  let f := modeState a h φ
  let R := Real.exp (-E*t/h)
  have hd := (state_smooth hL ha hm).contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hf := (hd.differentiableAt (by decide)).hasDerivAt
  have hf' := ((hd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hj : At (single a h E φ) t x (R * (-E * 1 / h) * f x)
      (R * deriv f x) (R * deriv (deriv f) x) := by
    refine ⟨(((((hasDerivAt_id' t).const_mul (-E)).div_const h).exp).mul_const _),
      hf.const_mul _,?_,?_⟩
    · unfold single
      rw [deriv_const_mul_field']
      exact hf'.const_mul _
    · filter_upwards [hd.eventually (by decide)] with y hy
      exact (hy.differentiableAt (by decide)).const_mul _
  have he := state_equation hL hh ha hm hx
  have ha' := ((ha.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).hasDerivAt
  rw [show (fun r => a r * modeState a h φ r) = a * modeState a h φ from rfl,
    (ha'.mul hf).deriv] at he
  refine ⟨_,_,_,hj,?_⟩
  rw [lower,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  change R * (-E * 1 / h) * f x - _ - _ - _ * (R*f x) = 0
  unfold f
  linear_combination -R * he

variable (u : Modes L a c h)

theorem state_eq : u.state = fun t x => ∑ j, single a h (u.E j) (u.φ j) t x := by
  funext t x
  simp only [Modes.state,adjoint,single,modeState,gauge,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem state_bdry (t : ℝ) : u.state t 0 = 0 ∧ u.state t L = 0 := by
  have hl (j) := (u.mode j).2.1
  have hr (j) := (u.mode j).2.2.1
  simp [Modes.state,adjoint,hl,hr]

theorem state_pde (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hh : 0 < h) :
    Satisfies L T a (lower L a c) h (· = 0) u.state := by
  rw [state_eq]
  constructor
  · apply continuousOn_finsetSum
    intro i _
    exact ((Real.continuous_exp.comp
      ((continuous_const.mul continuous_fst).div_const h)).continuousOn).mul
        ((state_smooth hL ha (u.mode i)).continuousOn.comp continuous_snd.continuousOn
          (fun _ hz => hz.2))
  · intro t ht x hx
    choose d e k hj he using fun i => single_pde hL ha hh (u.mode i) t hx
    refine ⟨_,_,_,At.sum hj,?_⟩
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, he,Finset.sum_const_zero]

theorem state_signs (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hh : 0 < h) :
    Sub L T a (lower L a c) h u.state ∧ Super L T a (lower L a c) h u.state ∧
    Sub L T a (lower L a c) h (-u.state) := by
  have hs := state_pde (T := T) u hL ha hh
  refine ⟨⟨hs.1,?_⟩,⟨hs.1,?_⟩,⟨hs.1.neg,?_⟩⟩ <;> intro t ht x hx <;>
    obtain ⟨_,_,_,hj,he⟩ := hs.2 t ht x hx
  · exact ⟨_,_,_,hj,he.le⟩
  · exact ⟨_,_,_,hj,he.ge⟩
  · refine ⟨_,_,_,hj.neg,?_⟩
    simp only [Pi.neg_apply]
    linarith

theorem state_trace (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (t : ℝ) :
    ∃ d : ℝ, HasDerivWithinAt (u.state t) d (Icc 0 L) 0 ∧ u.out t = h*d := by
  have hd (i : Fin u.n) := ((state_smooth hL ha (u.mode i)).differentiableOn (by decide) 0
    (left_mem_Icc.mpr hL.le)).hasDerivWithinAt.const_mul (Real.exp (-u.E i*t/h))
  rw [state_eq]
  refine ⟨_,HasDerivWithinAt.fun_sum (A := fun i => single a h (u.E i) (u.φ i) t)
    (u := Finset.univ) (fun i _ => hd i),?_⟩
  simp only [Modes.out,flux,state_left hL ha (u.mode _)]

end BoundaryControl.Proof.Parabolic
