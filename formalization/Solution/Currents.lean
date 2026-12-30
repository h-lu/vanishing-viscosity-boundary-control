module

public import Solution.WeightedJet

/-! Two currents and their divergence for regular jets. All identities are on t < T, with one-sided spatial traces. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Carleman.Weight


variable {L T U h t x : ℝ} {J : Jet} (W : Weight L T h)

def potT (z : Plane) :=
  2*h*W.k*W.r z.1^3*grad L z.2^2 + 2*W.k^2*W.r z.1^3*phase L z.2
def potX (z : Plane) :=
  -2*h*W.r z.1^2*grad L z.2 + W.k*W.r z.1^2*grad L z.2

theorem pot_t (ht : t < T) (x : ℝ) :
    HasDerivAt (fun s => W.pot (s,x)) (W.potT (t,x)) t := by
  have hd := (W.r_deriv ht).pow 2
  have he := ((((hd.const_mul h).mul_const (grad L x^2)).add
    ((hd.const_mul W.k).mul_const (phase L x))).sub_const W.D)
  convert he using 1 <;> try rfl
  simp only [potT, Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one]
  ring

theorem pot_x (t x : ℝ) :
    HasDerivAt (fun s => W.pot (t,s)) (W.potX (t,x)) x := by
  have hd := ((((grad_deriv L x).pow 2).const_mul (h * W.r t^2)).add
    ((phase_deriv L x).const_mul (W.k * W.r t^2))).sub_const W.D
  convert hd using 1 <;> try rfl
  simp only [potX, Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one]
  ring

def timeFlux (J : Jet) (z : Plane) := -h * J.x z^2 + W.pot z * J.u z^2

def spaceFlux (J : Jet) (z : Plane) :=
  2*h*J.x z*J.t z + 2*h^2*W.r z.1*grad L z.2*J.x z^2 -
    2*h^2*W.r z.1*J.x z*J.u z + 2*h*W.r z.1*grad L z.2*W.pot z*J.u z^2

def timeDiv (J : Jet) (z : Plane) :=
  -2*h*J.x z*J.tx z + W.potT z*J.u z^2 + 2*W.pot z*J.u z*J.t z

def spaceDiv (J : Jet) (z : Plane) :=
  2*h*(J.xx z * J.t z + J.x z * J.tx z) +
  2*h^2*W.r z.1*(-J.x z^2 + grad L z.2*2*J.x z*J.xx z) -
  2*h^2*W.r z.1*(J.xx z * J.u z + J.x z^2) +
  2*h*W.r z.1*((-W.pot z + grad L z.2 * W.potX z)*J.u z^2 +
    grad L z.2 * W.pot z * 2 * J.u z * J.x z)

theorem time_deriv (hU : U < T) (hj : Regular L U J) (ht : t ∈ Ioo 0 U) (hx : x ∈ Icc 0 L) :
    HasDerivAt (fun s => W.timeFlux J (s,x)) (W.timeDiv J (t,x)) t := by
  have hz : (t,x) ∈ box L U := ⟨Ioo_subset_Icc_self ht, hx⟩
  have hd := (hj.dt _ hz).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hd' := (hj.dtx _ hz).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have he := ((hd'.pow 2).const_mul (-h)).add ((W.pot_t (ht.2.trans hU) x).mul (hd.pow 2))
  convert he using 1 <;> try rfl
  simp only [timeDiv, Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one, Pi.pow_apply]
  ring

theorem space_deriv (hj : Regular L U J) (ht : t ∈ Icc 0 U) (hx : x ∈ Ioo 0 L) :
    HasDerivAt (fun s => W.spaceFlux J (t,s)) (W.spaceDiv J (t,x)) x := by
  have hz : (t,x) ∈ box L U := ⟨ht, Ioo_subset_Icc_self hx⟩
  have hu := (hj.dx _ hz).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hv := (hj.dxx _ hz).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have ht' := (hj.dxt _ hz).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hg := grad_deriv L x
  have h1 := (hv.const_mul (2*h)).mul ht'
  have h2 := (hg.const_mul (2*h^2*W.r t)).mul (hv.pow 2)
  have h3 := (hv.const_mul (2*h^2*W.r t)).mul hu
  have h4 := ((hg.const_mul (2*h*W.r t)).mul (W.pot_x t x)).mul (hu.pow 2)
  convert (((h1.add h2).sub h3).add h4) using 1 <;> try rfl
  simp only [spaceDiv, Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one, Pi.pow_apply, Pi.mul_apply]
  ring

theorem time_continuous (hU : U < T) (hj : Regular L U J) :
    ContinuousOn (W.timeFlux J) (box L U) := by
  have hp := W.pot_cont hU
  have hu := hj.u
  have hx := hj.x
  exact (continuousOn_const.mul (hx.pow 2)).add (hp.mul (hu.pow 2))

theorem space_continuous (hU : U < T) (hj : Regular L U J) :
    ContinuousOn (W.spaceFlux J) (box L U) := by
  have hp := W.pot_cont hU
  have hr := W.r_cont hU
  have hu := hj.u
  have hx := hj.x
  have ht := hj.t
  have hg : ContinuousOn (fun z : Plane => grad L z.2) (box L U) :=
    continuousOn_const.sub continuous_snd.continuousOn
  exact ((((continuousOn_const.mul hx).mul ht).add
    (((continuousOn_const.mul hr).mul hg).mul (hx.pow 2))).sub
      (((continuousOn_const.mul hr).mul hx).mul hu)).add
        ((((continuousOn_const.mul hr).mul hg).mul hp).mul (hu.pow 2))

theorem potT_cont (hU : U < T) : ContinuousOn W.potT (box L U) := by
  have hr := W.r_cont hU
  unfold potT grad phase
  fun_prop

theorem potX_cont (hU : U < T) : ContinuousOn W.potX (box L U) := by
  have hr := W.r_cont hU
  unfold potX grad
  fun_prop

theorem timeDiv_cont (hU : U < T) (hj : Regular L U J) :
    ContinuousOn (W.timeDiv J) (box L U) := by
  have hp := W.pot_cont hU
  have hr := W.r_cont hU
  have hu := hj.u
  have hx := hj.x
  have ht := hj.t
  have hm := hj.tx
  have hc := W.potT_cont hU
  exact (((continuousOn_const.mul hx).mul hm).add (hc.mul (hu.pow 2))).add
    (((continuousOn_const.mul hp).mul hu).mul ht)

theorem spaceDiv_cont (hU : U < T) (hj : Regular L U J) :
    ContinuousOn (W.spaceDiv J) (box L U) := by
  have hp := W.pot_cont hU
  have hr := W.r_cont hU
  have hu := hj.u
  have hx := hj.x
  have ht := hj.t
  have hxx := hj.xx
  have hm := hj.tx
  have hg : ContinuousOn (fun z : Plane => grad L z.2) (box L U) :=
    continuousOn_const.sub continuous_snd.continuousOn
  have hpx := W.potX_cont hU
  exact (((continuousOn_const.mul ((hxx.mul ht).add (hx.mul hm))).add
    ((continuousOn_const.mul hr).mul ((hx.pow 2).neg.add
      (((hg.mul continuousOn_const).mul hx).mul hxx)))).sub
    ((continuousOn_const.mul hr).mul ((hxx.mul hu).add (hx.pow 2)))).add
    ((continuousOn_const.mul hr).mul (((hp.neg.add (hg.mul hpx)).mul (hu.pow 2)).add
      ((((hg.mul hp).mul continuousOn_const).mul hu).mul hx)))

def part₁ (J : Jet) (z : Plane) := h * J.xx z + W.pot z * J.u z
def part₂ (J : Jet) (z : Plane) := J.t z + 2*h*W.r z.1*grad L z.2*J.x z - h*W.r z.1*J.u z

theorem divergence (J : Jet) (z : Plane) :
    W.timeDiv J z + W.spaceDiv J z =
      2 * W.part₁ J z * W.part₂ J z - bulk h W.k (W.r z.1) (grad L z.2)
        (phase L z.2) (J.u z) (J.x z) := by
  unfold timeDiv spaceDiv potT potX part₁ part₂ bulk
  ring

theorem conjugate (a b : ℝ → ℝ) (J : Jet) (z : Plane) :
    W.part₁ (W.weighted J) z + W.part₂ (W.weighted J) z +
      (a z.2 * (W.weighted J).x z +
        (a z.2 * W.r z.1 * grad L z.2 + b z.2) * (W.weighted J).u z) =
    W.w z * residual a b h J z := by
  dsimp only [part₁, part₂, weighted, logX, logT, pot, residual]
  ring

theorem div_bound {a b : ℝ → ℝ} (hc : ∀ x ∈ Icc 0 L, |a x| ≤ W.M ∧ |b x| ≤ W.M)
    (J : Jet) {z : Plane} (hz : z ∈ box L U) (hU : U < T) :
    W.timeDiv (W.weighted J) z + W.spaceDiv (W.weighted J) z ≤ 2*(residual a b h J z)^2 := by
  have ht := hz.1.2.trans_lt hU
  have hb := hc z.2 hz.2
  rw [W.divergence]
  exact cross_bound (W.w_pos _).le (W.w_one ht hz.2)
    (absorb W ht hz.1.1 hz.2 hb.1 hb.2 _ _) (W.conjugate a b J z)

end BoundaryControl.Proof.Carleman.Weight
