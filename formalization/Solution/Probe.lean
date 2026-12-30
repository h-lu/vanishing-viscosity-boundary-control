module

public import Solution.TiltBound

/-! An actual reflected flux with one distinguished level. Its rational transform is used only away from the spectral poles. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum.Forward

variable {L h x E R T s t d D y ε η τ : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

open HalfLine HalfLine.Tilt
open scoped Classical

variable {r u v : ℝ}


def probe (S : Finset (Level L a c h)) (i : Level L a c h) :=
  entry (insert i S) Level.rate i

def amplitude (S : Finset (Level L a c h)) (d : ℝ) := Real.exp (logProduct S d / h)

def transform (S : Finset (Level L a c h)) (i : Level L a c h) (s : ℝ) :=
  ∑ j ∈ insert i S, probe S i j / (j.rate+s)

theorem amplitude_pos (S : Finset (Level L a c h)) (d : ℝ) : 0 < amplitude S d :=
  Real.exp_pos _

theorem amplitude_eq (S : Finset (Level L a c h)) (hh : 0 < h)
    (hd : 0 ≤ d) (he : ∀ j ∈ S, d < j.energy) :
    amplitude S d = product S Level.rate (-(d/h)) := by
  rw [amplitude,logProduct,mul_div_cancel_left₀ _ hh.ne',Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  have hn := sub_pos.mpr (he j hj)
  have hp := hd.trans_lt (he j hj)
  rw [logRatio,Real.exp_sub,Real.exp_log (by positivity),Real.exp_log hn,
    factor,Level.rate,sub_neg_eq_add,← sub_eq_add_neg,← add_div,← sub_div,
    div_div_div_cancel_right₀ hh.ne']

theorem probe_main (hh : 0 < h) (hi : i ∉ S) (hp : 0 < i.energy)
    (he : ∀ j ∈ S, i.energy < j.energy) :
    probe S i i = amplitude S i.energy := by
  have hr := div_pos hp hh
  rw [probe,entry,pivot,Finset.erase_insert hi,← two_mul,Level.rate,← div_div,
    div_self (mul_pos (by norm_num) hr).ne',one_div,product,← Finset.prod_inv_distrib,
    amplitude_eq S hh hp.le he,product]
  apply Finset.prod_congr rfl
  intro j hj
  rw [factor,Level.rate,factor,sub_neg_eq_add,← sub_eq_add_neg,inv_div]

variable (G : Gapped L a c h)
include G

theorem transform_eq (hi : i ∉ S) (hs : ∀ j ∈ insert i S, 0 < j.rate+s) :
    transform S i s = product S Level.rate s / (i.rate+s) := by
  have hn (j : Level L a c h) (hj : j ∈ insert i S) : (j.rate:ℂ)+↑s ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (hs _ hj).ne'
  have he := fraction (fun j => div_pos (G.positive j) G.hh)
    (Level.rate_injective L a c G.hh) (Finset.mem_insert_self i S) hn
  rw [Finset.erase_insert hi,blaschke_real] at he
  unfold transform probe
  exact_mod_cast he.symm

theorem transform_tilt (hi : i ∉ S) (hd : 0 ≤ d) (he : ∀ j ∈ insert i S, d < j.energy) :
    transform S i (-(d/h)) = amplitude S d / (i.rate-d/h) := by
  rw [transform_eq G hi,amplitude_eq S G.hh hd (fun j hj => he j (Finset.mem_insert_of_mem hj)),
    sub_eq_add_neg]
  intro j hj
  rw [Level.rate,← sub_eq_add_neg,← sub_div]
  exact div_pos (sub_pos.mpr (he j hj)) G.hh

theorem probe_norm (S : Finset (Level L a c h)) (i : Level L a c h) :
    ‖packet (insert i S) Level.energy h (probe S i)‖ = ‖kernel i.rate‖ := by
  have he := reversed_gram (fun j => div_pos (G.positive j) G.hh)
    (Level.rate_injective L a c G.hh) zero_lt_one (Finset.mem_insert_self i S) i
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [reversed,packet,div_one] using! he

end BoundaryControl.Proof.Spectrum.Forward
