module

public import Solution.Clearance

/-! Reflection, translation and point evaluation on finite real spans after the margin. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum Contour HalfLine

variable {ι : Type} {S : Finset ι} {w b : ι → ℝ} {i j : ι} {h d γ T t u v s E y Ω θ : ℝ}
variable {z : ℂ}


open scoped Classical

def delayed (w : ι → ℝ) (h T : ℝ) (b : ι → ℝ) (i : ι) :=
  b i * Real.exp (-w i*T/h)

theorem delayed_signal (S : Finset ι) (w b : ι → ℝ) (h T t : ℝ) :
    signal S w h (delayed w h T b) t = signal S w h b (T+t) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [delayed,mul_assoc,← Real.exp_add,mul_add,add_div]

theorem Clearance.delayed_norm (M : Clearance S w h T d γ) (b : ι → ℝ) :
    ‖packet S w h (delayed w h T b)‖ ≤ lateFactor h d γ * ‖packet S w h b‖ := by
  have hp := lateFactor_pos (h := h) (d := d) M.hγ
  have hv := packet_ae S M.pos M.hh (delayed w h T b)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_square _ hv]
  apply le_trans _ (half_le_self (sq_nonneg _))
  refine tail_integral hv le_rfl (fun t ht => ?_)
  rw [delayed_signal]
  simpa using M.late b (le_add_of_nonneg_right ht)

theorem packet_ext (hw : ∀ i, 0 < w i) (hi : Function.Injective w) (hh : 0 < h)
    (hn : packet S w h b = 0) (hj : j ∈ S) : b j = 0 := by
  have he := congrArg (fun x => inner ℝ (reversed S w h j) x) hn
  rw [inner_zero_right,packet,inner_sum,Finset.sum_eq_single_of_mem j hj] at he
  · rw [real_inner_smul_right,reversed_inner hw hi hh hj] at he
    have hp : product (S.erase j) w (w j) ≠ 0 := pivot_ne S hw hi j
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hh.ne'
      (div_ne_zero hp (add_pos (hw j) (hw j)).ne'))
  · intro i h hne
    have he : product (S.erase j) w (w i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,h⟩) (by simp [factor])
    rw [real_inner_smul_right,reversed_inner hw hi hh hj,he,zero_div,mul_zero,mul_zero]

theorem reflect_span (S : Finset ι) (w : ι → ℝ) (h : ℝ) (b : ι → ℝ) :
    ∃ v, reflectPacket S w h b = packet S w h v := by
  refine ⟨fun j => ∑ i ∈ S, b i * entry S w i j,?_⟩
  simp only [reflectPacket,reversed,packet,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

def balance (S : Finset ι) (w : ι → ℝ) (h T : ℝ) (b : ι → ℝ) (i : ι) :=
  inner ℝ (reflectPacket S w h b) (kernel (w i/h)) +
    Real.exp (-w i*T/h) * inner ℝ (packet S w h b) (kernel (w i/h))

theorem test_balance (S : Finset ι) (w b x : ι → ℝ) (h T : ℝ) :
    ∑ i ∈ S, x i * balance S w h T b i =
      inner ℝ (reflectPacket S w h b) (packet S w h x) +
      inner ℝ (packet S w h b) (packet S w h (delayed w h T x)) := by
  simp only [balance,packet,inner_sum,real_inner_smul_right,delayed,mul_add,
    Finset.sum_add_distrib,mul_assoc]

theorem balance_bound (M : Clearance S w h T d γ) (hf : lateFactor h d γ ≤ 1/2)
    (hs : ∀ i ∈ S, balance S w h T b i = -s * Real.exp (-w i*T/h)) :
    ‖packet S w h b‖ ≤ 2 * |s| * lateFactor h d γ := by
  obtain ⟨x,hx⟩ := reflect_span S w h b
  have hn := reflect_norm S M.pos M.inj M.hh b
  rw [hx] at hn
  have he := test_balance S w b x h T
  have h₁ : ∑ i ∈ S, x i * balance S w h T b i = -s * signal S w h x T := by
    rw [signal,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hs _ hi,mul_left_comm]
  rw [h₁,hx,real_inner_self_eq_norm_sq,hn] at he
  have h₂ := M.late x (le_refl T)
  rw [hn,sub_self,neg_zero,Real.exp_zero,mul_one] at h₂
  have h₃ := (abs_real_inner_le_norm (packet S w h b) _).trans
    (mul_le_mul_of_nonneg_left (M.delayed_norm x) (norm_nonneg _))
  rw [hn] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg s)
  have h₅ := le_abs_self (-s * signal S w h x T)
  rw [abs_mul,abs_neg] at h₅
  rcases (norm_nonneg (packet S w h b)).eq_or_lt with h'|h'
  · rw [← h']
    exact mul_nonneg (by positivity) (lateFactor_pos M.hγ).le
  apply le_of_mul_le_mul_right _ h'
  linarith only [he,h₄,h₅,(neg_le_abs _).trans h₃,mul_le_mul_of_nonneg_right hf (sq_nonneg ‖packet S w h b‖)]

end BoundaryControl.Proof.Short
