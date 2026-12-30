module

public import Solution.ReverseAction

/-! The contribution of one level to the unweighted state, bounded by the action and the norm of the actual flux packet. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E R : ℝ} {z : ℂ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {T δ η ε M K : ℝ}
open HalfLine
variable {u : Modes L a c h} {b : Level L a c h → ℝ}


theorem exp_weight {r s : ℝ} (hh : 0 < h) (he : 0 < E) (hd : 0 < δ)
    (hr : r ≤ s-δ*E) :
    E/h * Real.exp (r/h) ≤ (2/δ)^2 * Real.exp (s/h) * (h/E) := by
  have hx : E/h ≤ 2/δ * Real.exp (δ*E/h/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have hn := Real.add_one_le_exp (δ*E/h/2)
    rw [mul_div_assoc] at hn ⊢
    linarith
  rw [show h/E = (E/h)⁻¹ by rw [inv_div],← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < E/h),mul_right_comm,← sq]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2)
    (Real.exp_pos _).le).trans
  rw [mul_pow,sq (Real.exp _),mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [show δ*E/h/2+δ*E/h/2+r/h = (δ*E+r)/h by ring]
  exact div_le_div_of_nonneg_right (by linarith) hh.le

namespace Band

variable (B : Band L a c 0)

def termFactor (δ M K : ℝ) :=
  B.pref^2 * B.attenuationFactor δ M K * (2/δ)^2

theorem termFactor_pos (hd : 0 < δ) (hm : 0 ≤ M) (K : ℝ) :
    0 < B.termFactor δ M K := by
  have := B.pref_pos
  have := B.attenuationFactor_pos δ hm K
  unfold termFactor
  positivity

end Band

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


include G in
theorem kernel_small (i : Level L a c h) (hs : h ≤ i.energy) : ‖kernel i.rate‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,G.kernel_eq,div_le_one (mul_pos (by norm_num) (G.positive i))]
  linarith [G.positive i]

theorem term_bound (ha : Negative L a) (hi : i ∈ S) (hs : h ≤ i.energy)
    (hx : x ∈ Icc 0 L) (b : Level L a c h → ℝ) (T : ℝ) :
    |b i / i.flux * Real.exp (-i.energy*T/h) * (gauge a h x * i.φ x)| ≤
      ‖packet S Level.energy h b‖ * G.B.pref^2 * i.rightFlux^2 *
      Real.exp ((P L a + A L a i.energy - T*i.energy)/h) := by
  have he := (G.positive i).le
  have hv := G.coeff_bound hi b
  rw [G.det_norm he] at hv
  have hu := G.det_upper he
  have hp := G.B.pref_pos
  have hq := G.y_pos he
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (G.B.pref * Real.exp (A L a i.energy/h) * |i.rightFlux| *
          (‖packet S Level.energy h b‖ * 1)) * Real.exp (-i.energy*T/h) *
          (G.B.pref * Real.exp (P L a/h) * |i.rightFlux|) := by
      have hf := hv.trans (mul_le_mul (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (G.kernel_small i hs) (norm_nonneg _))
        (by positivity) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
        (G.gauged_upper ha i hx) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [sub_div,add_div,sub_eq_add_neg,Real.exp_add,Real.exp_add,
        show -(T*i.energy/h) = -i.energy*T/h by ring,← sq_abs i.rightFlux]
      ring

theorem term_decay (ha : Negative L a) (hi : i ∈ S) (hh : h ≤ 1) (hl : h ≤ i.energy)
    (hd : 0 < δ) (hs : h*G.B.N ≤ δ) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 L, |D L (Q L a c h) t| ≤ M)
    (hr : ∀ t ∈ Icc 0 L, p a t ≤ K) (ht : tauReal L a ≤ T-δ)
    (hx : x ∈ Icc 0 L) (b : Level L a c h → ℝ) :
    |b i / i.flux * Real.exp (-i.energy*T/h) * (gauge a h x * i.φ x)| ≤
      G.B.termFactor δ M K * Real.exp (reverseSurplus L a T δ/h) *
        ‖packet S Level.energy h b‖ * (h/i.energy) := by
  have ha' := shifted_action G.B.hL G.B.ha.continuousOn G.B.m_pos hd ht
    (G.energy_shift i (show h*G.B.N ≤ 2*δ by linarith))
  have he := exp_weight G.hh (G.positive i) hd ha'
  have hp := G.B.attenuationFactor_pos δ hm K
  apply (G.term_bound ha hi hl hx b T).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.flux_decay hh hd hs hm hb hr i)
      (mul_nonneg (norm_nonneg _) (sq_nonneg _))) (Real.exp_pos _).le).trans
  have hw := mul_le_mul_of_nonneg_left he
    (show 0 ≤ ‖packet S Level.energy h b‖ * G.B.pref^2 * G.B.attenuationFactor δ M K
      by positivity)
  rw [sub_div,sub_eq_add_neg,Real.exp_add,← neg_div,← neg_mul] at hw
  unfold Band.termFactor
  linarith only [hw]

end Gapped

end BoundaryControl.Proof.Spectrum
