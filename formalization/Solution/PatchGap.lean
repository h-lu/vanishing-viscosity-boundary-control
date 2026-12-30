module

public import Solution.PatchCrossing

/-! A nonnegative local energy deficit and the first correction in the viscosity. -/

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


theorem A_smooth (B : Band L a c 0) :
    ContDiffOn ℝ 2 (BoundaryControl.A L a) (Ioi 0) := by
  have hm : 0 < m L a := by simpa using B.low
  have hs : ContDiffOn ℝ 2 (fun x : ℝ × ℝ => Real.sqrt (V a x.2+x.1))
      (Ioi 0 ×ˢ Icc 0 L) := by
    have hv : ContDiffOn ℝ 2 (V a) (Icc 0 L) := (V_smooth B.ha).of_le (by simp)
    exact ((hv.comp (s := Ioi (0:ℝ) ×ˢ Icc 0 L) contDiffOn_snd (fun _ h => h.2)).add contDiffOn_fst).sqrt
      (fun _ h => (add_pos (hm.trans_le (m_le B.ha.continuousOn h.2)) h.1).ne')
  exact ContDiffOn.parametric_integral (n := 2) (f := fun s x => Real.sqrt (V a x+s))
    isOpen_Ioi isCompact_Icc Ioo_subset_Icc_self hs measure_Ioo_lt_top.ne

theorem adjusted_smooth (B : Band L a c 0) :
    ContDiffOn ℝ 2 (adjusted L a) (Ioi 0) :=
  (contDiffOn_const.add (A_smooth B)).sub (contDiffOn_const.mul contDiffOn_id)

theorem horizontal {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (0,E)) :
    Tendsto (fun p : ℝ × ℝ => (f p - f (0,p.2))/p.1)
      ((𝓝[>] 0) ×ˢ 𝓝 E) (𝓝 (fderiv ℝ f (0,E) (1,0))) := by
  let l := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 E
  have ht : Tendsto (fun p : ℝ × ℝ => (p,((0:ℝ),p.2))) l (𝓝 ((0,E),(0,E))) :=
    ((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  have hd := hf.hasStrictFDerivAt (hf.differentiableAt (by decide)).hasFDerivAt (by decide)
  have he := (hd.isLittleO.comp_tendsto ht).norm_right.tendsto_div_nhds_zero
  have hh : ∀ᶠ p : ℝ × ℝ in l, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  rw [← zero_add (fderiv ℝ f (0,E) (1,0))]
  refine (he.add_const _).congr' ?_
  filter_upwards [hh] with p hp
  simp only [Function.comp_apply]
  rw [show p-(0,p.2) = p.1 • ((1,0) : ℝ × ℝ) by ext <;> simp,
    map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,Prod.norm_def,
    norm_one,norm_zero,max_eq_left zero_le_one,smul_eq_mul,mul_one]
  field_simp
  ring

namespace Patch

variable (J : Patch L a c)


def deficit (E : ℝ) := 2*area2 L J.y a c (0,E) - adjusted L a E
def slope (E : ℝ) := fderiv ℝ (area2 L J.y a c) (0,E) (1,0)
def profile (E : ℝ) := ratio L 0 J.y a c E * Real.exp (-2*J.slope E)
def modulator (h E : ℝ) := ratio L h J.y a c E *
  Real.exp (-2*((area2 L J.y a c (h,E)-area2 L J.y a c (0,E))/h))

variable (B : Band L a c 0)
include B


theorem pos (he : E ∈ Icc J.l J.r) : 0 < E := by
  have hm : 0 < m L a := by simpa using B.low
  exact hm.trans (J.range he).1

theorem gap_eq (he : E ∈ Icc J.l J.r) :
    J.deficit E = starTime L a*E - G L a E := by
  rw [deficit,J.barrier_last B he,G,adjusted]
  ring

theorem gap_nonneg (he : E ∈ Icc J.l J.r) : 0 ≤ J.deficit E := by
  rw [J.gap_eq B he]
  exact sub_nonneg.mpr (G_le_star B.hL B.ha.continuousOn (by simpa using B.low)
    (Ioo_subset_Icc_self (J.range he)))

theorem gap_zero (he : E ∈ Icc J.l J.r) : J.deficit E = 0 ↔ E ∈ Z L a := by
  rw [J.gap_eq B he,sub_eq_zero,eq_comm]
  exact ⟨fun h => ⟨Ioo_subset_Icc_self (J.range he),h⟩,fun h => h.2⟩

theorem gap_smooth : ContDiffOn ℝ 2 J.deficit (Icc J.l J.r) :=
  (contDiffOn_const.mul ((J.area B).comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ h => J.cover _ h))).sub ((adjusted_smooth B).mono (fun _ h => J.pos B h))

end Patch

end BoundaryControl.Proof.Endpoint
