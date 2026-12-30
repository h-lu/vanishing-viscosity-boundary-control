module

public import Solution.HalfLine

/-! Exact finite Cauchy projection. The reflection factors are derived from the half-line Gram identity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine

variable {ι : Type} {w : ι → ℝ} {S : Finset ι}

def factor (v s : ℝ) := (v-s)/(v+s)
def product (S : Finset ι) (w : ι → ℝ) (s : ℝ) := ∏ i ∈ S, factor (w i) s

theorem product_ne (hw : ∀ i, 0 < w i) (hi : Function.Injective w)
    {i : ι} (hn : i ∉ S) : product S w (w i) ≠ 0 := by
  unfold product
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact div_ne_zero (sub_ne_zero.mpr (fun h => hn (hi h ▸ hj)))
    (add_pos (hw j) (hw i)).ne'

private theorem step_gram {s t l u v b : ℝ} (hs : 0 < s) (ht : 0 < t) (hl : 0 < l)
    (hb : b ≠ 0) :
    u*v*(1/(s+t)) - u*(2*l)/((s+l)*b) * (b*v*(1/(l+t))) -
      v*(2*l)/((t+l)*b) * (u*b*(1/(s+l)) -
        u*(2*l)/((s+l)*b) * (b*b*(1/(l+l)))) =
      (factor l s * u) * (factor l t * v) * (1/(s+t)) := by
  unfold factor
  field_simp
  ring

/-- The residuals retain the evaluations of every vector orthogonal to the
selected exponentials. Their joint Gram matrix is known without a limit. -/
theorem residuals (S : Finset ι) (hw : ∀ i, 0 < w i) (hi : Function.Injective w) :
    ∃ R : ℝ → Space,
      (∀ s > 0, ∀ t > 0, inner ℝ (R s) (R t) =
        product S w s * product S w t * (1/(s+t))) ∧
      (∀ f : Space, (∀ i ∈ S, inner ℝ f (kernel (w i)) = 0) →
        ∀ s > 0, inner ℝ f (R s) = inner ℝ f (kernel s)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨kernel,fun _ hs _ ht => by simp [product,gram hs ht],fun _ _ _ _ => rfl⟩
  | @insert i S hn ih =>
    obtain ⟨R,hR,hf⟩ := ih
    let b := product S w (w i)
    have hb : b ≠ 0 := product_ne hw hi hn
    let d := fun s => product S w s * (2*w i) / ((s+w i)*b)
    refine ⟨fun s => R s - d s • R (w i),?_,?_⟩
    · intro s hs t ht
      have he (z : ℝ) : product (insert i S) w z = factor (w i) z * product S w z :=
        Finset.prod_insert hn
      rw [inner_sub_right,real_inner_smul_right,inner_sub_left,inner_sub_left,
        real_inner_smul_left,real_inner_smul_left,hR s hs t ht,hR (w i) (hw i) t ht,
        hR s hs (w i) (hw i),hR (w i) (hw i) (w i) (hw i),he,he]
      exact step_gram hs ht (hw i) hb
    · intro f ho s hs
      have hg := hf f (fun j hj => ho j (Finset.mem_insert_of_mem hj))
      rw [inner_sub_right,real_inner_smul_right,hg _ (hw i),ho i (Finset.mem_insert_self _ _),
        mul_zero,sub_zero,hg s hs]

theorem combination_norm {α : Type} (A : Finset α) (u v : α → Space)
    (d : α → ℝ) (he : ∀ i ∈ A, ∀ j ∈ A, inner ℝ (u i) (u j) = inner ℝ (v i) (v j)) :
    ‖∑ i ∈ A, d i • u i‖ = ‖∑ i ∈ A, d i • v i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j hj i hi]

theorem projection_bound {α : Type} (S : Finset ι) (hw : ∀ i, 0 < w i)
    (hi : Function.Injective w) (f : Space)
    (ho : ∀ i ∈ S, inner ℝ f (kernel (w i)) = 0)
    (A : Finset α) (r d : α → ℝ) (hr : ∀ i ∈ A, 0 < r i) :
    |inner ℝ f (∑ i ∈ A, d i • kernel (r i))| ≤
      ‖f‖ * ‖∑ i ∈ A, d i • (product S w (r i) • kernel (r i))‖ := by
  obtain ⟨R,hR,hf⟩ := residuals S hw hi
  have he := combination_norm A (fun i => R (r i))
    (fun i => product S w (r i) • kernel (r i)) d (by
      intro i hi j hj
      rw [hR _ (hr i hi) _ (hr j hj),real_inner_smul_left,real_inner_smul_right,
        gram (hr i hi) (hr j hj),mul_assoc])
  rw [← he]
  have eq : inner ℝ f (∑ i ∈ A, d i • kernel (r i)) = inner ℝ f (∑ i ∈ A, d i • R (r i)) := by
    rw [inner_sum,inner_sum]
    exact Finset.sum_congr rfl fun i h => by
      rw [real_inner_smul_right,real_inner_smul_right,hf f ho (r i) (hr i h)]
  rw [eq]
  exact abs_real_inner_le_norm _ _

end BoundaryControl.Proof.HalfLine
