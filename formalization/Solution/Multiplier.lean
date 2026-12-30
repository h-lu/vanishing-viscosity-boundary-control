module

public import Solution.Pivot

/-! Flux coefficients from a half-line packet. The spectral window multiplier has a fixed sign after its pole is included. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}


open HalfLine
open scoped Classical

def multiplier (S : Finset (Level L a c h)) (i : Level L a c h) :=
  2*i.energy/(h*pivot S Level.energy i)

theorem energy_injective (L : ℝ) (a c : ℝ → ℝ) (h : ℝ) :
    Function.Injective (Level.energy (L := L) (a := a) (c := c) (h := h)) :=
  fun i j e => i.energy_inj j e

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


include G

theorem pivot_nonzero (S : Finset (Level L a c h)) (i : Level L a c h) :
    pivot S Level.energy i ≠ 0 := pivot_ne S G.positive (energy_injective _ _ _ _) i

theorem right_ne (i : Level L a c h) : i.rightFlux ≠ 0 := by
  intro hn
  have hb := G.H.residue_eq i
  simp [hn] at hb

theorem multiplier_limit (i : Level L a c h) :
    Tendsto (fun R => (multiplier (G.window R) i:ℂ)) atTop
      (𝓝 (-G.H.det (-↑i.energy) * (i.flux:ℂ) * i.rightFlux)) := by
  have hp := Complex.ofReal_ne_zero.mpr (G.positive i).ne'
  have hd := G.det_ne (z := -↑i.energy) (by simpa using (G.positive i).le)
  have hh := Complex.ofReal_ne_zero.mpr G.hh.ne'
  have hr := G.H.residue_eq i
  have hn : deriv G.H.det i.energy ≠ 0 := by intro h; simp [h] at hr
  have ht := (tendsto_const_nhds (x := (2:ℂ)*i.energy)).div
    ((G.pivot_limit i).const_mul (h:ℂ)) (mul_ne_zero hh
      (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hn) hd))
  have he : (2:ℂ)*i.energy /
      (h * (-(2:ℂ)*i.energy * deriv G.H.det i.energy / G.H.det (-↑i.energy))) =
      -G.H.det (-↑i.energy) * (i.flux:ℂ) * i.rightFlux := by
    field_simp
    linear_combination hr
  rw [he] at ht
  apply ht.congr
  intro R
  simp [multiplier]

theorem abs_multiplier_mono {U : Finset (Level L a c h)} (hs : S ⊆ U) (i : Level L a c h) :
    |multiplier S i| ≤ |multiplier U i| := by
  have hh := G.hh
  have hn := abs_pos.mpr (G.pivot_nonzero U i)
  simp only [multiplier,abs_div,abs_mul,abs_of_pos hh]
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos hh hn)
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [pivot,pivot,product,product,Finset.abs_prod,Finset.abs_prod]
  apply Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.erase_subset_erase i hs)
    (fun _ _ => abs_nonneg _)
  intro j _ _
  have hi := G.positive i
  have hj := G.positive j
  rw [factor,abs_div,abs_of_pos (add_pos hj hi),div_le_iff₀ (add_pos hj hi)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_multiplier_le (S : Finset (Level L a c h)) (i : Level L a c h) :
    |multiplier S i| ≤ ‖G.H.det (-↑i.energy)‖ * |i.flux| * |i.rightFlux| := by
  have ht := (G.multiplier_limit i).norm
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs] at ht
  apply ge_of_tendsto ht
  filter_upwards [G.cofinal.eventually (eventually_ge_atTop S)] with R hR
  exact G.abs_multiplier_mono hR i

theorem window_sign {s : ℝ} (hi : i ∈ G.window R) (hrs : R ≤ s) :
    0 < multiplier (G.window s) i * multiplier (G.window R) i := by
  have hs : (G.window R).erase i ⊆ (G.window s).erase i :=
    Finset.erase_subset_erase i fun _ hj => G.mem_window.mpr ((G.mem_window.mp hj).trans_le hrs)
  have hm : 0 < pivot (G.window s) Level.energy i * pivot (G.window R) Level.energy i := by
    let u := fun j : Level L a c h => factor j.energy i.energy
    have hp : 0 < ∏ j ∈ (G.window s).erase i \ (G.window R).erase i, u j := by
      apply Finset.prod_pos
      intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
      have hne := (Finset.mem_erase.mp h₁).1
      have hl : R ≤ j.energy := le_of_not_gt fun h =>
        h₂ (Finset.mem_erase.mpr ⟨hne,G.mem_window.mpr h⟩)
      exact div_pos (sub_pos.mpr ((G.mem_window.mp hi).trans_le hl))
        (add_pos (G.positive j) (G.positive i))
    have hq := mul_pos hp (sq_pos_of_ne_zero (G.pivot_nonzero (G.window R) i))
    rw [sq,← mul_assoc] at hq
    exact (show (∏ j ∈ (G.window s).erase i \ (G.window R).erase i, u j) *
      pivot (G.window R) Level.energy i = pivot (G.window s) Level.energy i from
        Finset.prod_sdiff (f := u) hs) ▸ hq
  rw [multiplier,multiplier,div_mul_div_comm,mul_mul_mul_comm h]
  exact div_pos (mul_self_pos.mpr (mul_pos (by norm_num) (G.positive i)).ne')
    (mul_pos (mul_pos G.hh G.hh) hm)

end Gapped

end BoundaryControl.Proof.Spectrum
