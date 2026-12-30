module

public import Solution.Rectangle
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Continuous one-sided jets on the full test rectangle, including equality of mixed partials. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof


/-- The five values that occur in the two integration-by-parts currents. -/
structure Jet where
  u : ScalarField
  t : ScalarField
  x : ScalarField
  xx : ScalarField
  tx : ScalarField

/-- The entries of a jet are certified by slice derivatives, including the two
possible orders of differentiation for the mixed entry. -/
structure Regular (L T : ℝ) (J : Jet) : Prop where
  u : ContinuousOn J.u (box L T)
  t : ContinuousOn J.t (box L T)
  x : ContinuousOn J.x (box L T)
  xx : ContinuousOn J.xx (box L T)
  tx : ContinuousOn J.tx (box L T)
  dt : ∀ z ∈ box L T, HasDerivWithinAt (fun r => J.u (r,z.2)) (J.t z) (Icc 0 T) z.1
  dx : ∀ z ∈ box L T, HasDerivWithinAt (fun r => J.u (z.1,r)) (J.x z) (Icc 0 L) z.2
  dxx : ∀ z ∈ box L T, HasDerivWithinAt (fun r => J.x (z.1,r)) (J.xx z) (Icc 0 L) z.2
  dtx : ∀ z ∈ box L T, HasDerivWithinAt (fun r => J.x (r,z.2)) (J.tx z) (Icc 0 T) z.1
  dxt : ∀ z ∈ box L T, HasDerivWithinAt (fun r => J.t (z.1,r)) (J.tx z) (Icc 0 L) z.2
  dir : ∀ t ∈ Icc 0 T, J.u (t,0) = 0 ∧ J.u (t,L) = 0

def partialOn (L T : ℝ) (ψ : ScalarField) (v z : Plane) : ℝ :=
  fderivWithin ℝ ψ (box L T) z v

def jets (L T : ℝ) (ψ : ScalarField) : Jet where
  u := ψ
  t := partialOn L T ψ (1,0)
  x := partialOn L T ψ (0,1)
  xx := partialOn L T (partialOn L T ψ (0,1)) (0,1)
  tx := partialOn L T (partialOn L T ψ (0,1)) (1,0)

variable {L T : ℝ} {ψ : ScalarField} {J : Jet} {z : Plane}

theorem box_unique (hL : 0 < L) (hT : 0 < T) : UniqueDiffOn ℝ (box L T) :=
  (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hL)

private theorem partial_t (hd : DifferentiableOn ℝ ψ (box L T)) (hz : z ∈ box L T) :
    HasDerivWithinAt (fun r => ψ (r,z.2)) (partialOn L T ψ (1,0) z) (Icc 0 T) z.1 :=
  (hd z hz).hasFDerivWithinAt.comp_hasDerivWithinAt (t := box L T) z.1
    (((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)).hasDerivWithinAt)
      fun _ ht => ⟨ht, hz.2⟩

private theorem partial_x (hd : DifferentiableOn ℝ ψ (box L T)) (hz : z ∈ box L T) :
    HasDerivWithinAt (fun r => ψ (z.1,r)) (partialOn L T ψ (0,1) z) (Icc 0 L) z.2 :=
  (hd z hz).hasFDerivWithinAt.comp_hasDerivWithinAt (t := box L T) z.2
    (((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)).hasDerivWithinAt)
      fun _ hx => ⟨hz.1, hx⟩

private theorem partial_twice (hL : 0 < L) (hT : 0 < T)
    (hψ : ContDiffOn ℝ 2 ψ (box L T)) (hz : z ∈ box L T) (v w : Plane) :
    partialOn L T (partialOn L T ψ v) w z =
      fderivWithin ℝ (fderivWithin ℝ ψ (box L T)) (box L T) z w v := by
  have hu := box_unique hL hT
  have hd := (hψ.fderivWithin hu (m := 1) (by decide)).differentiableOn (by decide) z hz
  unfold partialOn
  rw [fderivWithin_clm_apply (hu z hz) hd (differentiableWithinAt_const v)]
  simp

private theorem partial_swap (hL : 0 < L) (hT : 0 < T)
    (hψ : ContDiffOn ℝ 2 ψ (box L T)) (hz : z ∈ box L T) (v w : Plane) :
    partialOn L T (partialOn L T ψ v) w z = partialOn L T (partialOn L T ψ w) v z := by
  have hcl : z ∈ closure (interior (box L T)) := by
    rwa [box, interior_prod_eq, closure_prod_eq, closure_interior_Icc hT.ne,
      closure_interior_Icc hL.ne]
  rw [partial_twice hL hT hψ hz v w, partial_twice hL hT hψ hz w v]
  exact ((hψ z hz).isSymmSndFDerivWithinAt
    (by rw [minSmoothness_of_isRCLikeNormedField]) (box_unique hL hT) hcl hz).eq w v

theorem regular_jets (hL : 0 < L) (hT : 0 < T)
    (hψ : ContDiffOn ℝ 2 ψ (box L T)) (hb : ∀ t ∈ Icc 0 T, ψ (t,0) = 0 ∧ ψ (t,L) = 0) :
    Regular L T (jets L T ψ) := by
  have hu := box_unique hL hT
  have h1 (v) : ContDiffOn ℝ 1 (partialOn L T ψ v) (box L T) :=
    (hψ.fderivWithin hu (by decide)).clm_apply contDiffOn_const
  have h2 (v w) : ContinuousOn (partialOn L T (partialOn L T ψ v) w) (box L T) :=
    (((h1 v).fderivWithin hu (m := 0) (by decide)).clm_apply contDiffOn_const).continuousOn
  have hd := hψ.differentiableOn (by decide)
  have hv (v) := (h1 v).differentiableOn (by decide)
  refine ⟨hψ.continuousOn, (h1 _).continuousOn, (h1 _).continuousOn, h2 _ _, h2 _ _,
    fun _ hz => partial_t hd hz, fun _ hz => partial_x hd hz,
    fun _ hz => partial_x (hv _) hz, fun _ hz => partial_t (hv _) hz, ?_, hb⟩
  intro z hz
  have hx := partial_x (hv (1,0)) hz
  rw [partial_swap hL hT hψ hz] at hx
  exact hx

/-- The boundary values vanish as functions of time, hence so do their time derivatives. -/
theorem Regular.zero_time (hr : Regular L T J) (hL : 0 < L) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : J.t (t,0) = 0 ∧ J.t (t,L) = 0 := by
  have aux (x : ℝ) (hx : x ∈ Icc 0 L) (hb : ∀ s ∈ Icc 0 T, J.u (s,x) = 0) :
      J.t (t,x) = 0 := by
    have hd := hr.dt (t,x) ⟨ht, hx⟩
    have hd' : HasDerivWithinAt (fun s => J.u (s,x)) 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr hb (hb _ ht)
    exact (hd.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hd'.derivWithin (uniqueDiffOn_Icc hT t ht))
  exact ⟨aux _ (left_mem_Icc.mpr hL.le) (fun s hs => (hr.dir s hs).1),
    aux _ (right_mem_Icc.mpr hL.le) (fun s hs => (hr.dir s hs).2)⟩

theorem Regular.trace (hr : Regular L T J) (hL : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun x => J.u (t,x)) (Icc 0 L) 0 = J.x (t,0) :=
  (hr.dx (t,0) ⟨ht, left_mem_Icc.mpr hL.le⟩).derivWithin
    (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le))

theorem Regular.second (hr : Regular L T J) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Ioo 0 L) :
    deriv (deriv (fun r => J.u (t,r))) x = J.xx (t,x) := by
  have he : deriv (fun r => J.u (t,r)) =ᶠ[𝓝 x] fun r => J.x (t,r) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with r hr'
    exact ((hr.dx (t,r) ⟨ht, Ioo_subset_Icc_self hr'⟩).hasDerivAt
      (Icc_mem_nhds hr'.1 hr'.2)).deriv
  exact (((hr.dxx (t,x) ⟨ht, Ioo_subset_Icc_self hx⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq he).deriv

/-- The zero-order coefficient of the expanded test operator. -/
def lower (L : ℝ) (a c : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin a (Icc 0 L) x - c x

def residual (a b : ℝ → ℝ) (h : ℝ) (J : Jet) (z : Plane) : ℝ :=
  J.t z + h * J.xx z + a z.2 * J.x z + b z.2 * J.u z

def observation (h : ℝ) (J : Jet) (t : ℝ) : ℝ := h * J.x (t,0)

variable {a b c : ℝ → ℝ} {h : ℝ}

theorem lower_cont (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContinuousOn c (Icc 0 L)) : ContinuousOn (lower L a c) (Icc 0 L) :=
  ((ha.derivWithin (uniqueDiffOn_Icc hL) (m := 0) (by simp)).continuousOn).sub hc

theorem Regular.res_cont (hr : Regular L T J) (ha : ContinuousOn a (Icc 0 L))
    (hb : ContinuousOn b (Icc 0 L)) : ContinuousOn (residual a b h J) (box L T) :=
  ((hr.t.add (continuousOn_const.mul hr.xx)).add ((x_cont ha).mul hr.x)).add ((x_cont hb).mul hr.u)

theorem Regular.obs_cont (hr : Regular L T J) (hL : 0 < L) :
    ContinuousOn (observation h J) (Icc 0 T) :=
  continuousOn_const.mul (time_cont hr.x (left_mem_Icc.mpr hL.le))

theorem Regular.operator (hr : Regular L T J) (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) :
    (fun z : Plane => testOperator a c h J.u z.1 z.2) =ᵐ[area L T]
      residual a (lower L a c) h J := by
  filter_upwards [ae_inside L T] with ⟨t,x⟩ hz
  obtain ⟨ht, hx⟩ := hz
  have hm : (t,x) ∈ box L T := ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hx⟩
  have hd := (ha.differentiableOn (by simp) x hm.2).hasDerivWithinAt
  have hd' := (hd.mul (hr.dx (t,x) hm)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  dsimp only [residual, lower, testOperator]
  rw [((hr.dt (t,x) hm).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv, hr.second hm.1 hx,
    show (fun r => a r * J.u (t,r)) = a * (fun r => J.u (t,r)) from rfl, hd'.deriv]
  ring

end BoundaryControl.Proof
