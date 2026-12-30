module

public import Solution.Sturm
public import Solution.Maximum

/-! A stationary Dirichlet lift to test delayed flux moments. All boundary values are imposed in the original interval. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

open Dirichlet

variable {q : ℝ → ℝ} {r : ℝ}

theorem lift_exists (U : Potential L) : ∃ ψ : ℝ → ℝ, Smooth L ψ ∧ ψ 0 = 1 ∧ ψ L = 0 ∧
    ∀ x ∈ Ioo 0 L, deriv (deriv ψ) x = U.w x * ψ x := by
  let l := fun x => 1 - x/L
  have hl : Smooth L l := contDiffOn_const.sub (contDiffOn_id.div_const L)
  let f := fun x => -(U.w x * l x)
  have hf : ContinuousOn f (Icc 0 L) := (U.cont.mul hl.continuousOn).neg
  let g := (memLp_dx hf).toLp _
  let w := U.pre g
  let ψ := solution w + l
  have hc : ContinuousOn ψ (Icc 0 L) := (solution_cont U.hL w).add hl.continuousOn
  have hR : U.R g =ᵐ[dx L] solution w := green_ae U.hL w
  have he : w =ᵐ[dx L] fun x => -(U.w x * ψ x) := by
    have he' : w = g - mult U.cont (U.R g) := eq_sub_of_add_eq (U.split g)
    filter_upwards [mult_ae U.cont (U.R g), hR,(memLp_dx hf).coeFn_toLp,
      Lp.coeFn_sub g (mult U.cont (U.R g))] with x h₁ h₂ h₃ h₄
    change g x = f x at h₃
    rw [← he'] at h₄
    rw [h₄,Pi.sub_apply,h₁,h₂,h₃]
    simp only [ψ,Pi.add_apply,f]
    ring
  have hk : ContinuousOn (fun x => -(U.w x * ψ x)) (Icc 0 L) := (U.cont.mul hc).neg
  have hs := solution_C2 U.hL hk he
  refine ⟨ψ,hs.add hl,?_,?_,fun x hx => ?_⟩
  · simp [ψ,solution_zero,l]
  · simp [ψ,solution_right U.hL,l,div_self U.hL.ne']
  have hder (y : ℝ) : HasDerivAt l (-(1/L)) y :=
    ((hasDerivAt_id' y).div_const L).const_sub _
  have heq : deriv ψ =ᶠ[𝓝 x] fun y => deriv (solution w) y + (-(1/L)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ((D_at hs hy).differentiableAt.hasDerivAt.add (hder y)).deriv
  rw [heq.deriv_eq,deriv_add_const,solution_second U.hL hk he hx,neg_neg]

theorem compare_ode (hq : ∀ x ∈ Ioo 0 L, 0 < q x)
    (hu : Smooth L u) (hl : u 0 ≤ 0) (hr : u L ≤ 0)
    (hd : ∀ x ∈ Ioo 0 L, q x * u x ≤ deriv (deriv u) x) :
    ∀ y ∈ Icc 0 L, u y ≤ 0 := by
  intro y hy
  by_contra! h
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hy⟩ hu.continuousOn
  have hp := h.trans_le (hmax hy)
  have hxi : x ∈ Ioo 0 L :=
    ⟨hx.1.lt_of_ne (fun he => hp.not_ge (he ▸ hl)),
      hx.2.lt_of_ne (fun he => hp.not_ge (he.symm ▸ hr))⟩
  have hn := Icc_mem_nhds hxi.1 hxi.2
  exact (mul_pos (hq x hxi) hp).not_ge ((hd x hxi).trans
    (Parabolic.max_second (hmax.isLocalMax hn) (hu.continuousOn.continuousAt hn)))

theorem gauge_ode (H : Medium L a c h) (hx : x ∈ Ioo 0 L) :
    h^2 * deriv (deriv (gauge a h)) x = (Q L a c h x - h*c x) * gauge a h x := by
  have hd (y : ℝ) (hy : y ∈ Ioo 0 L) :
      HasDerivAt (gauge a h) (gauge a h y * (-(a y / 2)/h)) y :=
    (((F_deriv H.hL H.ha.continuousOn (Ioo_subset_Icc_self hy)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).neg.div_const h).exp
  have ha := ((H.ha.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).hasDerivAt
  have heq : deriv (gauge a h) =ᶠ[𝓝 x] gauge a h * (fun y => -(a y / 2)/h) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hd y hy).deriv
  erw [heq.deriv_eq, ((hd x hx).mul ((ha.div_const 2).neg.div_const h)).deriv,
    Q,W,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),V,p,div_pow,sq_abs]
  have hh := H.hh
  simp only [Pi.neg_apply]
  field_simp
  ring

structure Lift (L : ℝ) (a c : ℝ → ℝ) (h r : ℝ) where
  ψ : ℝ → ℝ
  smooth : Smooth L ψ
  left : ψ 0 = 1
  right : ψ L = 0
  ode : ∀ x ∈ Ioo 0 L, h^2 * deriv (deriv ψ) x = (Q L a c h x + h*r) * ψ x
  bounds : ∀ x ∈ Icc 0 L, 0 ≤ ψ x ∧ ψ x ≤ gauge a h x

theorem lift_of_gap (H : Medium L a c h) (hc : ∀ x ∈ Icc 0 L, 0 ≤ c x+r)
    (hq : ∀ x ∈ Icc 0 L, h^2 ≤ Q L a c h x + h*r) : Nonempty (Lift L a c h r) := by
  have hh := H.hh
  let U : Potential L := ⟨H.hL,fun x => (Q L a c h x + h*r)/h^2,
    (H.cont.add continuousOn_const).div_const _,fun x hx => (one_le_div (by positivity)).mpr
      (hq x hx)⟩
  obtain ⟨ψ,hs,hl,hr,hd⟩ := lift_exists U
  have he (x : ℝ) (hx : x ∈ Ioo 0 L) :
      h^2 * deriv (deriv ψ) x = (Q L a c h x + h*r) * ψ x := by
    rw [hd x hx]
    change h^2 * ((Q L a c h x + h*r)/h^2 * ψ x) = _
    field_simp
  have hp (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 < U.w x :=
    zero_lt_one.trans_le (U.positive _ (Ioo_subset_Icc_self hx))
  refine ⟨⟨ψ,hs,hl,hr,he,?_⟩⟩
  have hn := compare_ode hp hs.neg (by simp [hl]) (by simp [hr]) (fun x hx => by
    simp [hd x hx])
  have hg : Smooth L (gauge a h) := (gauge_smooth H.hL H.ha _).of_le (by simp)
  have hu : ∀ x ∈ Icc 0 L, (ψ - gauge a h) x ≤ 0 := by
    apply compare_ode hp (hs.sub hg)
    · simp [hl,gauge,F]
    · simp only [hr,sub_nonpos]
      exact (Real.exp_pos _).le
    intro x hx
    have hd₁ : deriv (ψ-gauge a h) =ᶠ[𝓝 x] (deriv ψ - deriv (gauge a h)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact deriv_sub (D_at hs hy).differentiableAt (D_at hg hy).differentiableAt
    have hd₂ {v : ℝ → ℝ} (hv : Smooth L v) :=
      ((hv.contDiffAt (Icc_mem_nhds hx.1 hx.2)).derivWithin (m := 1) le_rfl).differentiableAt
        one_ne_zero
    erw [hd₁.deriv_eq,deriv_sub (hd₂ hs) (hd₂ hg),hd x hx]
    have hv : deriv (deriv (gauge a h)) x ≤ U.w x * gauge a h x := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
      rw [gauge_ode H hx,← mul_assoc]
      change _ ≤ h^2 * ((Q L a c h x + h*r)/h^2) * gauge a h x
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne')]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hh.le (hc x (Ioo_subset_Icc_self hx))]) (Real.exp_pos _).le
    linarith
  exact fun x hx => ⟨neg_nonpos.mp (hn x hx),sub_nonpos.mp (hu x hx)⟩

end BoundaryControl.Proof.Spectrum
