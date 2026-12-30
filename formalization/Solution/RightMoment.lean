module

public import Solution.RightLift

/-! Exact dual pairing against the right Dirichlet lift, with the original unweighted observation on (0,T). -/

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


theorem real_relation (H : Medium L a c h) (i : Level L a c h) (E : ℝ) :
    (i.energy-E) * pair L (H.y E) i.φ = -h * H.y E L * i.rightFlux := by
  let f := fun t => h * (H.vel E t * i.φ t - H.y E t * (h * D L i.φ t))
  let g := fun t => (i.energy-E) * (H.y E t * i.φ t)
  have r := H.flow E
  have s := i.flow H
  have hc : ContinuousOn f (Icc 0 L) :=
    continuousOn_const.mul ((r.vc.mul s.uc).sub (r.uc.mul s.vc))
  have hg : ContinuousOn g (Icc 0 L) := continuousOn_const.mul (r.uc.mul s.uc)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt f (g t) t := by
    have hh := H.hh
    convert (((r.dv _ ht).mul (s.du _ ht)).sub
      ((r.du _ ht).mul (s.dv _ ht))).const_mul h using 1
    unfold g
    field_simp
    ring
  rw [pair,← integral_const_mul]
  apply (primitive H.hL hc hg hd).trans
  simp only [f,i.left,i.right,H.y_zero,Level.rightFlux]
  ring

namespace Gapped

open Determinant

variable (G : Gapped L a c h)


def moment (i : Level L a c h) (T : ℝ) :=
  Real.exp (-i.energy*T/h) * (-h*i.rightFlux/(i.energy+1))

theorem right_moment (g : Groups u S b) (T : ℝ) :
    pair L G.test (u.state T) = ∑ i ∈ S, b i / i.flux * moment i T := by
  let f := fun i : Level L a c h =>
    (b i/i.flux*Real.exp (-i.energy*T/h)) / G.H.y (-1) L
  have he : pair L G.test (u.state T) =
      pair L (G.H.y (-1)) (series S f) := by
    apply integral_congr_ae
    filter_upwards [ae_Icc L] with x hx
    rw [g.state_real G.H hx,series,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : gauge a h x ≠ 0 := Real.exp_ne_zero _
    unfold test f
    field_simp
  rw [he,pair_series S f (G.H.flow _).uc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := G.positive i
  have hy := G.y_pos zero_le_one
  have hf := i.flux_ne G.H
  have hm := real_relation G.H i (-1)
  rw [sub_neg_eq_add] at hm
  unfold f moment
  field_simp
  linear_combination b i * hm

theorem test_norm (ha : Negative L a) (hc : ∀ x ∈ Icc 0 L, 0 ≤ 1+h*c x) :
    ‖(memLp_dx G.test_cont).toLp _‖ ≤ Real.sqrt L * Real.exp (-P L a/h) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_square _ (memLp_dx G.test_cont).coeFn_toLp,mul_pow,Real.sq_sqrt G.B.hL.le]
  exact square_cell_upper G.B.hL.le G.test_cont (fun _ ht => G.test_le ha hc ht)

include G

theorem packet_norm (g : Groups u S b) (hT : 0 ≤ T) {p : Data T}
    (hp : p =ᵐ[dx T] fun t => u.out (T-t)) :
    ‖p‖ ≤ ‖packet S Level.energy h b‖ := by
  have hv : packet S Level.energy h b =ᵐ[measure] u.out := by
    rw [g.signal_eq]
    exact packet_ae S G.positive G.hh b
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [u.norm_out hp,half_split hv hT]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

theorem test_bound {C : ℝ} (ha : Negative L a) (hc : ∀ x ∈ Icc 0 L, 0 ≤ 1+h*c x)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hb : cost L a c h T ≤ ENNReal.ofReal C)
    (S : Finset (Level L a c h)) (b : Level L a c h → ℝ) :
    (∑ i ∈ S, b i/i.flux * moment i T) ≤
      Real.sqrt L * Real.exp (-P L a/h) * (C * ‖packet S Level.energy h b‖) := by
  obtain ⟨u,g⟩ := groups_realized G.H S b
  obtain ⟨p,q,hp,hq⟩ := u.realize G.B.hL G.B.ha T
  let v := (memLp_dx G.test_cont).toLp _
  have he : pair L G.test (u.state T) = inner ℝ v q := by
    rw [pairing _ q hq]
    apply integral_congr_ae
    filter_upwards [(memLp_dx G.test_cont).coeFn_toLp] with x hx
    exact congrArg (· * u.state T x) hx.symm
  have hq' := (observed_iff G.B.hL G.B.ha hC).mp hb p q ⟨u,hp,hq⟩
  rw [← G.right_moment g,he]
  apply (le_abs_self _).trans
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (G.test_norm ha hc)
    (hq'.trans (mul_le_mul_of_nonneg_left (G.packet_norm g hT hp) hC))
    (norm_nonneg _) (by positivity))

end Gapped

end BoundaryControl.Proof.Spectrum
