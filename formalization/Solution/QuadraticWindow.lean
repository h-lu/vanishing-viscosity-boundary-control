module

public import Solution.EdgeCurvature

/-! Construction of the shrinking window at a terminal quadratic maximum. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Endpoint.Edge

open Spectrum Turning Short Wave Average
open scoped Classical

variable {L h E T M N R K δ η ε r s t x y z b v k l d : ℝ} {a c q u w : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i : Level L a c h}

variable {σ τ γ p A₀ Y ρ C : ℝ} {f g : ℝ → ℝ}


variable (B : Band L a c 0)
include B


theorem windows (hd : D L (V a) L = 0) (hs : D L (D L (V a)) L < 0) : Windows L a c := by
  let k := -D L (D L (V a)) L/2
  have hk : 0 < k := half_pos (neg_pos.mpr hs)
  obtain ⟨N,hN,hn,hb⟩ := coefficient_bounds B
  have hp := zero_lt_one.trans_le hN
  obtain ⟨C,e,he,hc,h₁,h₂⟩ := scales hk N
  have hC := he.trans hc
  let M := max N (max C (N*C+1))
  have hm : N ≤ M := le_max_left _ _
  have hm₁ : C ≤ M := by unfold M; simp
  have hm₂ : N*C+1 ≤ M := by unfold M; simp
  have ht := ((d_smooth B.hL (d_smooth B.hL (V_smooth B.ha))).continuousOn _
    (right_mem_Icc.mpr B.hL.le)).tendsto.eventually_le_const
      (show D L (D L (V a)) L < -k by unfold k; linarith)
  refine ⟨k*e/2,M,4*N,by positivity,hp.trans_le hm,?_⟩
  filter_upwards [segment B.hL C ht,Ioc_mem_nhdsGT zero_lt_one,
    Ioc_mem_nhdsGT (mul_pos hk he)] with r ht hr hr' h E hh hE hθ
  have hr₀ := hr.1
  have hr₁ : r^2 ≤ r := by nlinarith [hr.2]
  have hv : h*N ≤ r^2/4 := by linarith only [hθ]
  have hh' : h ≤ 1 := by linarith only [hv,hr₁,hr.2,mul_le_mul_of_nonneg_left hN hh.le]
  let y := L-C*r
  let z := L-e*r
  have h₃ : 0 ≤ y := sub_nonneg.mpr ht.1
  have h₄ : y < z := sub_lt_sub_left (mul_lt_mul_of_pos_right hc hr₀) L
  have h₅ : z < L := sub_lt_self _ (mul_pos he hr₀)
  have hy := Icc_subset_Icc_left (b := L) h₃
  have hx (x) (hx : x ∈ Icc y L) : k*(L-x) ≤ D L (V a) x :=
    lower_slope B.hL (V_smooth B.ha) hd (hy hx) (fun _ h => ht.2 _ (Icc_subset_Icc_left hx.1 h))
  have hq (x) (hx : x ∈ Icc y L) : |Q L a c h x-V a x| ≤ r^2/4 :=
    (variation B hh (hy hx)).trans ((mul_le_mul_of_nonneg_left hn hh.le).trans hv)
  have hw (x) (hx : x ∈ Icc y L) : |h*D L (W L a c) x| ≤ r^2/4 := by
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (hb x (hy hx)).2.1 hh.le).trans hv
  have h₆ : L-y = C*r := sub_sub_cancel _ _
  have hj : y ∈ Icc y L := left_mem_Icc.mpr (h₄.trans h₅).le
  refine ⟨y,z,hr₀,by positivity,hN.trans hm,h₃,h₄,h₅,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h₆]; exact mul_le_mul_of_nonneg_right hm₁ hr₀.le
  · have ha := lower_drop (V_smooth B.ha) (hy hj) hx
    rw [h₆] at ha
    linarith only [sq_nonneg r,ha,hE,(abs_le.mp (hq y hj)).2,mul_le_mul_of_nonneg_right h₁ (sq_nonneg r)]
  · intro x ht
    have hj := Icc_subset_Icc_left h₄.le ht
    have ha := drop_bound B hd (fun t ht => (hb t ht).1) (hy hj)
    have hg : L-x ≤ e*r := by unfold z at ht; linarith [ht.1]
    linarith only [(abs_le.mp ha).2,(abs_le.mp (hq x hj)).1,hE,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg r),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) hg 2) hp.le]
  · linarith only [hE,(abs_le.mp (hq L (right_mem_Icc.mpr hj.2))).2,sq_nonneg r]
  · intro x ht
    have hj := Icc_subset_Icc_right h₅.le ht
    have hg : e*r ≤ L-x := by unfold z at ht; linarith [ht.2]
    rw [q_deriv B h (hy hj)]
    linarith only [hx x hj,mul_le_mul_of_nonneg_left hg hk.le,(abs_le.mp (hw x hj)).1,
      mul_le_mul_of_nonneg_right hr'.2 hr₀.le,sq_nonneg r]
  · intro x ht
    rw [q_deriv B h (hy ht)]
    refine (abs_add_le _ _).trans ?_
    have ha := slope_bound B hd (fun t ht => (hb t ht).1) (hy ht)
    linarith only [ha,hw x ht,hr₁,hr₀,mul_le_mul_of_nonneg_right hm₂ hr₀.le,
      mul_le_mul_of_nonneg_left ((sub_le_sub_left ht.1 L).trans_eq h₆) hp.le]
  exact fun _ ht => ((hb _ (hy ht)).2.2 h hh hh').trans hm

theorem deep (hz : V a L ∈ Z L a) : Deep L a c := by
  rcases (slope_sign B hz).lt_or_eq with hs|hs
  · exact deep_flat B (.inl hs)
  rcases lt_or_ge (D L (D L (V a)) L) 0 with hk|hk
  · exact deep_windows B hz (windows B hs hk)
  exact deep_flat B (.inr ⟨hs,hk⟩)

end BoundaryControl.Proof.Endpoint.Edge
