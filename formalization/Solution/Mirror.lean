module

public import Solution.Fractions

/-! The scaled exponential packet and its norm-preserving reflection are vectors in the real half-line L² space. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.HalfLine

variable {ι : Type} {S : Finset ι} {w : ι → ℝ} {i j : ι} {z : ℂ} {h : ℝ}


def packet (S : Finset ι) (w : ι → ℝ) (h : ℝ) (b : ι → ℝ) :=
  ∑ j ∈ S, b j • kernel (w j/h)

def signal (S : Finset ι) (w : ι → ℝ) (h : ℝ) (b : ι → ℝ) (t : ℝ) :=
  ∑ j ∈ S, b j * Real.exp (-w j*t/h)

theorem packet_ae (S : Finset ι) (hw : ∀ i, 0 < w i) (hh : 0 < h) (b : ι → ℝ) :
    packet S w h b =ᵐ[measure] signal S w h b := by
  let v := fun j => b j • kernel (w j/h)
  have he (i : ι) : v i =ᵐ[measure] fun t => b i * Real.exp (-w i*t/h) := by
    filter_upwards [Lp.coeFn_smul (b i) (kernel (w i/h)), kernel_ae (div_pos (hw i) hh)]
      with t h₁ h₂
    change (b i • kernel (w i/h) : Space) t = _
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul,show -(w i / h)*t = -w i*t/h by ring]
  refine (Lp.coeFn_finsetSum S v).trans ?_
  filter_upwards [(eventually_all_finset S).mpr (fun i _ => he i)] with t ht
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl ht

theorem gram_scaled (hw : ∀ i, 0 < w i) (hh : 0 < h) (i j : ι) :
    inner ℝ (kernel (w i/h)) (kernel (w j/h)) = h/(w i+w j) := by
  rw [gram (div_pos (hw i) hh) (div_pos (hw j) hh),← add_div,one_div,inv_div]

variable [DecidableEq ι]

theorem fraction_real (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hi : i ∈ S)
    {t : ℝ} (ht : 0 < t) :
    product (S.erase i) w t / (w i+t) = ∑ j ∈ S, entry S w i j / (w j+t) := by
  have hz (j : ι) (_ : j ∈ S) : (w j:ℂ)+↑t ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (hw j) ht).ne'
  have he := fraction hw hwi hi hz
  rw [blaschke_real] at he
  exact_mod_cast he

def reversed (S : Finset ι) (w : ι → ℝ) (h : ℝ) (i : ι) := packet S w h (entry S w i)

theorem reversed_inner (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hh : 0 < h)
    (hi : i ∈ S) (j : ι) :
    inner ℝ (reversed S w h i) (kernel (w j/h)) =
      h * (product (S.erase i) w (w j) / (w i+w j)) := by
  rw [reversed,packet,sum_inner,fraction_real hw hwi hi (hw j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left,gram_scaled hw hh]
  ring

theorem reversed_gram (hw : ∀ i, 0 < w i) (hwi : Function.Injective w) (hh : 0 < h)
    (hi : i ∈ S) (j : ι) :
    inner ℝ (reversed S w h i) (reversed S w h j) =
      inner ℝ (kernel (w i/h)) (kernel (w j/h)) := by
  change inner ℝ (reversed S w h i) (packet S w h (entry S w j)) = _
  rw [packet,inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_right,reversed_inner hw hwi hh hi,gram_scaled hw hh,
      entry,← show pivot S w i = product (S.erase i) w (w i) from rfl]
    have hp := pivot_ne S hw hwi i
    have := hw i
    have := hw j
    field_simp
    ring
  · intro k hk hne
    have he : product (S.erase i) w (w k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,hk⟩) (by simp [factor])
    rw [real_inner_smul_right,reversed_inner hw hwi hh hi,he,zero_div,mul_zero,mul_zero]

def reflectPacket (S : Finset ι) (w : ι → ℝ) (h : ℝ) (b : ι → ℝ) :=
  ∑ j ∈ S, b j • reversed S w h j

theorem reflect_norm (S : Finset ι) (hw : ∀ i, 0 < w i) (hwi : Function.Injective w)
    (hh : 0 < h) (b : ι → ℝ) :
    ‖reflectPacket S w h b‖ = ‖packet S w h b‖ :=
  combination_norm S _ _ b fun _ hi j _ => reversed_gram hw hwi hh hi j

end BoundaryControl.Proof.HalfLine
