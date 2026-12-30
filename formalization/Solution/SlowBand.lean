module

public import Solution.MovingLimit

/-! A uniform positive band for the determinant equation with two controlled derivatives. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Amplitude

open Spectrum Turning Short Edge Distribution
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}

variable {ι : Type} {l₀ : Filter ι} {α β : ι → ℝ}


structure Slow (M L h : ℝ) (q g : ℝ → ℝ) : Prop where
  hl : 0 < L
  hh : 0 < h
  one : 1 ≤ M
  small : M^2*h ≤ 1/2
  qc : ContinuousOn q (Icc 0 L)
  gc : ContinuousOn g (Icc 0 L)
  pos : ∀ t ∈ Icc 0 L, 0 < q t
  inv : ∀ t ∈ Icc 0 L, (Real.sqrt (q t))⁻¹ ≤ M
  bound : ∀ t ∈ Icc 0 L, |g t| ≤ M*q t
  dq : ∀ t ∈ Ioo 0 L, HasDerivAt q (g t) t
  dg : ∀ t ∈ Ioo 0 L, ∃ r, HasDerivAt g r t ∧ |r| ≤ M*q t

def potential (L h : ℝ) (a c : ℝ → ℝ) (E t : ℝ) := Q L a c h t - -E

theorem slow_band (B : Band L a c 0) :
    ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E : ℝ, 0 ≤ E →
      Slow M L h (potential L h a c E) (D L (Q L a c h)) := by
  obtain ⟨N,hn,hb⟩ := q_bounds B
  let s := Band.gap L a 0
  have hs : 0 < s := B.gap_pos
  let M := max 1 (max (N/s) (Real.sqrt s)⁻¹)
  have hm : 1 ≤ M := le_max_left _ _
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have hm₁ : N/s ≤ M := by unfold M; simp
  have hm₂ : (Real.sqrt s)⁻¹ ≤ M := by unfold M; simp
  refine ⟨M,?_⟩
  filter_upwards [B.eventually_gap,Ioc_mem_nhdsGT zero_lt_one,
    Ioc_mem_nhdsGT (show 0 < (1/2)/M^2 by positivity)] with h hg hh hl E he
  have hq := q_smooth B h
  have ha (x) (hx : x ∈ Icc 0 L) : s ≤ potential L h a c E x := by
    rw [potential,sub_neg_eq_add]
    exact (hg x hx).trans (add_le_add le_rfl he)
  have ht (x) (hx : x ∈ Icc 0 L) : N ≤ M*potential L h a c E x :=
    ((div_le_iff₀ hs).mp hm₁).trans (mul_le_mul_of_nonneg_left (ha _ hx) hm'.le)
  refine ⟨B.hL,hh.1,hm,(le_div_iff₀' (sq_pos_of_pos hm')).mp hl.2,
    hq.continuousOn.sub continuousOn_const,(d_smooth B.hL hq).continuousOn,
    fun t ht => hs.trans_le (ha _ ht),?_,fun x hx => ((hb h hh.1 hh.2 x hx).1.trans
      (ht x hx)),fun _ hx => (d_at hq hx).sub_const _,?_⟩
  · intro t ht
    rw [← one_div]
    exact (one_div_le_one_div_of_le (Real.sqrt_pos_of_pos hs)
      (Real.sqrt_le_sqrt (ha _ ht))).trans (by simpa using hm₂)
  intro t hx
  have hj := Ioo_subset_Icc_self hx
  exact ⟨_,d_at (d_smooth B.hL hq) hx,((hb h hh.1 hh.2 _ hj).2.trans (ht _ hj))⟩

end BoundaryControl.Proof.Endpoint.Amplitude
