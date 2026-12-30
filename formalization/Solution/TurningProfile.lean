module

public import Solution.LayerConvergence

/-! Identification of all cluster values via profiles on the full rescaled line. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Turning

open Spectrum
open scoped Classical

variable {M N L R h A B x y z t r s b k p d f g ε : ℝ} {q u v w : ℝ → ℝ}


theorem Ratio.limit {ι : Type} {f : Filter ι} [NeBot f] {a b : ι → ℝ}
    (ha : Tendsto a f (𝓝 x)) (hb : Tendsto b f (𝓝 y)) (h : ∀ᶠ i in f, Ratio d (a i) (b i)) :
    Ratio d x y :=
  ⟨le_of_tendsto_of_tendsto ha (hb.mul_const _) (h.mono fun _ h => h.left),
    le_of_tendsto_of_tendsto hb (ha.mul_const _) (h.mono fun _ h => h.right)⟩

variable {l : Filter (Layer M)} [NeBot l] (hl : l ≤ layers M)
  (hu : ∀ t, Tendsto (fun a => a.u t) l (𝓝 (u t)))
  (hv : ∀ t, Tendsto (fun a => a.v t) l (𝓝 (v t)))


include hl hu hv in
theorem profile_exists (ho : Tendsto Layer.output l (𝓝 z)) :
    ∃ P : Profile M, P.out = z := by
  refine ⟨⟨u,v,z,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro t
    apply limit_derivative (G := Layer.v) (local_box t) hu (joint_v hl hv t)
    filter_upwards [(layers_long M (|t|+1)).filter_mono hl] with a ht
    exact ⟨a.uc.mono (Icc_subset_Icc (neg_le_neg ht.1) ht.2),
      fun _ h => a.du _ (Ioo_subset_Ioo (neg_le_neg ht.1) ht.2 h)⟩
  · intro t
    apply limit_derivative (G := fun a s => a.q s*a.u s) (local_box t) hv
      ((joint_q hl t).mul (joint_u hl hu t))
    filter_upwards [(layers_long M (|t|+1)).filter_mono hl] with a ht
    exact ⟨a.vc.mono (Icc_subset_Icc (neg_le_neg ht.1) ht.2),
      fun _ h => a.dv _ (Ioo_subset_Ioo (neg_le_neg ht.1) ht.2 h)⟩
  · intro t ht
    exact ge_of_tendsto (hu t) (((layer_points M t).filter_mono hl).mono fun a h =>
      a.up t ⟨h.1,ht⟩)
  · intro t ht
    exact ge_of_tendsto (hv t) (((layer_points M t).filter_mono hl).mono fun a h =>
      a.vp t ⟨h.1,ht⟩)
  · intro R hr hs
    have hj := (q_limit M (-R)).mono_left hl
    rw [neg_neg] at hj
    have hp := zero_lt_one.trans_le hr
    have hb := (hj.sqrt.sqrt.mul (hu (-R))).add
      ((hv (-R)).div hj.sqrt.sqrt (by positivity))
    exact Ratio.limit (d := tailError M R) (((area_limit M hp.le).mono_left hl).neg.rexp) hb
      (((layers_long M R).filter_mono hl).mono fun a h => a.incoming hr hs h.1)
  intro R hr hs
  have hj := ((q_limit M R).mono_left hl).neg
  rw [neg_neg] at hj
  have hp := zero_lt_one.trans_le hr
  have hb := (((hv R).pow 2).add (hj.mul ((hu R).pow 2))).div hj.sqrt (by positivity)
  exact Ratio.limit hb ho (((layers_long M R).filter_mono hl).mono fun a h => a.outgoing hr hs h.2)

theorem profile_ultra (l : Ultrafilter (Layer M)) (hl : (l : Filter (Layer M)) ≤ layers M) :
    ∃ P : Profile M, Tendsto Layer.output (l : Filter (Layer M)) (𝓝 P.out) := by
  obtain ⟨B,hb⟩ := bounded_output M
  obtain ⟨z,hz⟩ := bounded_ultra (F := Layer.output) (l := l) ⟨B,hb.filter_mono hl⟩
  have h (t : ℝ) : ∃ x y : ℝ,
      Tendsto (fun a => a.u t) (l : Filter (Layer M)) (𝓝 x) ∧
      Tendsto (fun a => a.v t) (l : Filter (Layer M)) (𝓝 y) := by
    obtain ⟨K,_,hk⟩ := bounded_local M |t|
    have hh := (hk.filter_mono hl).mono fun _ h => h t (abs_le.mp le_rfl)
    obtain ⟨x,hx⟩ := bounded_ultra (l := l) (F := fun a => a.u t)
      ⟨K,hh.mono fun _ h => h.1⟩
    obtain ⟨y,hy⟩ := bounded_ultra (l := l) (F := fun a => a.v t)
      ⟨K,hh.mono fun _ h => h.2⟩
    exact ⟨x,y,hx,hy⟩
  choose u v hu hv using h
  obtain ⟨P,hP⟩ := profile_exists hl hu hv hz
  exact ⟨P,hP.symm ▸ hz⟩

end BoundaryControl.Proof.Turning
