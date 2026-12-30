module

public import Solution.Simple

/-! Finite expansions at distinct energy levels. Repeated energies and identically zero summands are allowed. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

variable (S : Finset (Level L a c h)) (d : Level L a c h → ℝ)

def series (S : Finset (Level L a c h)) (d : Level L a c h → ℝ) (x : ℝ) :=
  ∑ i ∈ S, d i * i.φ x

theorem series_smooth : Smooth L (series S d) :=
  ContDiffOn.sum fun i _ => contDiffOn_const.mul i.smooth

theorem series_left : series S d 0 = 0 := by simp [series, Level.left]
theorem series_right : series S d L = 0 := by simp [series, Level.right]

theorem series_D (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    D L (series S d) x = ∑ i ∈ S, d i * D L i.φ x :=
  (HasDerivWithinAt.fun_sum (A := fun i x => d i * i.φ x)
    (fun i _ => ((i.smooth.differentiableOn (by decide) _ hx).hasDerivWithinAt.const_mul
      (d i)))).derivWithin (uniqueDiffOn_Icc hL _ hx)

theorem pair_series (hu : ContinuousOn u (Icc 0 L)) :
    pair L u (series S d) = ∑ i ∈ S, d i * pair L u i.φ := by
  have hf (i : Level L a c h) (_ : i ∈ S) :
      Integrable (fun x => d i * (u x * i.φ x)) (dx L) :=
    (integrable_dx (hu.mul i.cont)).const_mul _
  unfold pair series
  simp_rw [Finset.mul_sum, mul_left_comm (u _) (d _)]
  rw [integral_finsetSum _ hf]
  simp only [integral_const_mul]

theorem pair_coord (H : Medium L a c h) {i : Level L a c h} (hi : i ∈ S) :
    pair L i.φ (series S d) = d i := by
  rw [pair_series _ _ i.cont,Finset.sum_eq_single_of_mem _ hi,i.norm,mul_one]
  exact fun j _ hne => by rw [i.off j H hne.symm,mul_zero]

theorem series_energy (H : Medium L a c h) :
    form L a c h (series S d) (series S d) = ∑ i ∈ S, i.energy * d i ^ 2 := by
  let v := series S d
  let f := fun i : Level L a c h => fun x =>
    d i * (h^2 * (D L i.φ x * D L v x) + Q L a c h x * (i.φ x * v x))
  have hf (i : Level L a c h) (_ : i ∈ S) : Integrable (f i) (dx L) :=
    (integrable_dx (form_cont H i.smooth (series_smooth S d))).const_mul _
  have aux (x w : ℝ) (hx : x ∈ Icc 0 L) :
      h^2 * (D L (series S d) x * w) + Q L a c h x * (series S d x * v x) =
      ∑ i ∈ S, d i * (h^2 * (D L i.φ x * w) + Q L a c h x * (i.φ x * v x)) := by
    rw [series_D S d H.hL hx]
    unfold series
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc
    _ = ∫ x, ∑ i ∈ S, f i x ∂dx L := by
      apply integral_congr_ae
      filter_upwards [ae_Icc L] with x hx
      exact aux x (D L v x) hx
    _ = _ := by
      rw [integral_finsetSum S hf]
      apply Finset.sum_congr rfl
      intro i hi
      unfold f
      rw [integral_const_mul]
      change d i * form L a c h i.φ (series S d) = _
      rw [form_mode H i.mode (series_smooth S d) (series_left S d) (series_right S d),
        pair_coord S d H hi]
      ring

theorem mode_level (hL : 0 < L) (hu : Mode L a c h E u) :
    EqOn u 0 (Icc 0 L) ∨ ∃ i : Level L a c h, E = i.energy := by
  by_cases hz : EqOn u 0 (Icc 0 L)
  · exact .inl hz
  unfold EqOn at hz
  push Not at hz
  obtain ⟨x,hx,hn⟩ := hz
  have hp : 0 < pair L u u := by
    rw [pair,integral_dx hL.le]
    exact intervalIntegral.integral_pos hL (hu.1.continuousOn.mul hu.1.continuousOn)
      (fun _ _ => mul_self_nonneg _) ⟨x,hx,mul_self_pos.mpr hn⟩
  let s := (Real.sqrt (pair L u u))⁻¹
  have he : pair L (fun y => s*u y) (fun y => s*u y) = 1 := by
    calc
      _ = s^2 * pair L u u := by
        rw [pair,pair,← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      _ = 1 := by
        rw [show s^2 = (pair L u u)⁻¹ by rw [show s = _ from rfl,inv_pow,Real.sq_sqrt hp.le]]
        exact inv_mul_cancel₀ hp.ne'
  exact .inr ⟨⟨E,_,mode_scale hu s,he⟩,rfl⟩

def expands (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ᶠ S : Finset (Level L a c h) in atTop,
    EqOn u (series S (fun i => pair L i.φ u)) (Icc 0 L)

theorem mode_expands (H : Medium L a c h) (hu : Mode L a c h E u) : expands L a c h u := by
  classical
  rcases mode_level H.hL hu with hz|⟨i,rfl⟩
  · apply Eventually.of_forall
    intro S x hx
    rw [hz hx,Pi.zero_apply,series]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have he : pair L i.φ u = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_Icc L] with y hy
      simp [hz hy]
    rw [he,zero_mul]
  obtain ⟨s,he⟩ := i.simple H hu
  filter_upwards [eventually_ge_atTop ({i} : Finset (Level L a c h))] with S hS
  have hi : i ∈ S := hS (Finset.mem_singleton_self i)
  intro x hx
  rw [series,Finset.sum_eq_single_of_mem _ hi]
  · have hq : pair L i.φ u = s := by
      calc
        _ = s * pair L i.φ i.φ := by
          rw [pair,pair,← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [ae_Icc L] with y hy
          rw [he hy]
          ring
        _ = _ := by rw [i.norm,mul_one]
    rw [hq]
    exact he hx
  · intro j _ hn
    rw [orthogonal H j.mode hu (fun e => hn (j.energy_inj i e)),zero_mul]

theorem modes_expand (H : Medium L a c h) (z : Modes L a c h) :
    expands L a c h (fun x => ∑ j, z.φ j x) := by
  have he : ∀ᶠ S : Finset (Level L a c h) in atTop, ∀ j,
      EqOn (z.φ j) (series S (fun i => pair L i.φ (z.φ j))) (Icc 0 L) :=
    eventually_all.mpr fun j => mode_expands H (z.mode j)
  filter_upwards [he] with S hs
  have hf (i : Level L a c h) : pair L i.φ (fun x => ∑ j, z.φ j x) =
      ∑ j, pair L i.φ (z.φ j) := by
    unfold pair
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ (fun j _ =>
      integrable_dx (i.cont.mul (z.mode j).1.continuousOn))
  intro x hx
  simp only [series,hf,Finset.sum_mul]
  rw [Finset.sum_comm (s := S)]
  exact Finset.sum_congr rfl fun j _ => hs j hx

end BoundaryControl.Proof.Spectrum
