module

public import Solution.BoundaryLift
public import Solution.SpectralSum
public import Solution.Duality

/-! Forcing a full family of scalar moments by a bounded, explicitly tested initial state. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Spectrum

variable {L h x E J : ℝ} {a c u v : ℝ → ℝ}

variable {r T C : ℝ}

theorem lift_small_h (hL : 0 < L) (ha : ContDiffOn ℝ ∞ a (Icc 0 L))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) (hm : 0 < m L a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (Lift L a c h r) := by
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  let r := |N|+1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, h^2 < m L a / 2 :=
    (continuous_id.pow 2).continuousWithinAt (gt_mem_nhds (by simpa using half_pos hm))
  filter_upwards [potential_gap hL ha hc (half_lt_self hm), he,self_mem_nhdsWithin]
    with h hq h₂ (hh : 0 < h)
  apply lift_of_gap ⟨hL,ha,hc,hh⟩
  · intro x hx
    have hn := hN x hx
    rw [Real.norm_eq_abs] at hn
    unfold r
    linarith [(abs_le.mp hn).1,le_abs_self N]
  · exact fun x hx => h₂.le.trans ((hq x hx).trans (le_add_of_nonneg_right
      (mul_nonneg hh.le hr.le)))

namespace Lift

variable (B : Lift L a c h r)

def y (x : ℝ) := B.ψ x / gauge a h x

theorem y_cont (H : Medium L a c h) : ContinuousOn B.y (Icc 0 L) :=
  B.smooth.continuousOn.div (gauge_smooth H.hL H.ha h).continuousOn (fun _ _ => Real.exp_ne_zero _)

def data (H : Medium L a c h) : Data L := (memLp_dx (B.y_cont H)).toLp _

theorem data_norm (H : Medium L a c h) : ‖B.data H‖ ≤ Real.sqrt L := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_square (B.data H) (memLp_dx (B.y_cont H)).coeFn_toLp]
  calc
    _ ≤ ∫ _ : ℝ, (1:ℝ) ∂dx L := by
      apply integral_mono_ae (integrable_dx ((B.y_cont H).pow 2)) (integrable_const _)
      filter_upwards [ae_Icc L] with x hx
      have hpos : 0 < gauge a h x := Real.exp_pos _
      have hu : 0 ≤ B.y x := div_nonneg (B.bounds x hx).1 hpos.le
      have hv : B.y x ≤ 1 := (div_le_one hpos).mpr (B.bounds x hx).2
      exact pow_le_one₀ hu hv
    _ = _ := by rw [dx,setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left H.hL.le,
      smul_eq_mul,mul_one]

theorem form_lift (H : Medium L a c h) (i : Level L a c h) :
    form L a c h B.ψ i.φ = -(h*r) * pair L B.ψ i.φ := by
  let f := fun x => h^2 * (D L B.ψ x * i.φ x)
  let g := fun x => h^2 * (D L B.ψ x * D L i.φ x) + Q L a c h x * (B.ψ x * i.φ x)
      - (-(h*r)) * (B.ψ x * i.φ x)
  have hf : ContinuousOn f (Icc 0 L) :=
    continuousOn_const.mul ((D_cont H.hL B.smooth).mul i.cont)
  have he : ContinuousOn (fun x => -(h*r) * (B.ψ x * i.φ x)) (Icc 0 L) :=
    continuousOn_const.mul (B.smooth.continuousOn.mul i.cont)
  have hg : ContinuousOn g (Icc 0 L) := (form_cont H B.smooth i.smooth).sub he
  have hd (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt f (g x) x := by
    convert ((DD_at B.smooth hx).mul (D_at i.smooth hx)).const_mul (h^2) using 1
    unfold g
    linear_combination -i.φ x * B.ode x hx
  apply sub_eq_zero.mp
  rw [form,pair,← integral_const_mul,← integral_sub
    (integrable_dx (form_cont H B.smooth i.smooth)) (integrable_dx he)]
  exact (primitive H.hL hf hg hd).trans (by simp [f,i.left,i.right])

theorem pair_lift (H : Medium L a c h) (i : Level L a c h) (hr : 0 < r)
    (he : 0 < i.energy) : pair L B.ψ i.φ = i.flux / (i.rate + r) := by
  have hh := H.hh
  have hp : 0 < i.rate := div_pos he hh
  have hg := green_formula H i.mode B.smooth
  rw [form_symm,B.form_lift H,pair_symm,B.left,B.right] at hg
  rw [pair_symm,eq_div_iff (by positivity : i.rate+r ≠ 0),Level.rate,Level.flux]
  field_simp
  linarith

theorem moment (H : Medium L a c h) {f : Data T} (hf : TerminalZero L a c h T (B.data H) f)
    (i : Level L a c h) (hr : 0 < r) (he : 0 < i.energy) :
    (∫ t, f (T-t) * Real.exp (-i.rate*t) ∂dx T) + Real.exp (-i.rate*T) / (i.rate+r) = 0 := by
  have hu := hf 1 (fun _ => i.energy) (fun _ => i.φ) (fun _ => i.mode)
  have h₁ : (∫ x, B.data H x * adjoint a h (n := 1) (fun _ => i.energy)
      (fun _ => i.φ) T x ∂dx L) = Real.exp (-i.rate*T) * pair L B.ψ i.φ := by
    rw [pair,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(memLp_dx (B.y_cont H)).coeFn_toLp] with x hx
    rw [data,hx]
    simp [adjoint,y,gauge,Level.rate,div_mul_eq_mul_div]
    field_simp
  have h₂ : (∫ t, f (T-t) * flux L h (n := 1) (fun _ => i.energy) (fun _ => i.φ) t ∂dx T) =
      i.flux * (∫ t, f (T-t) * Real.exp (-i.rate*t) ∂dx T) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp [flux,Level.flux,Level.rate,D,div_mul_eq_mul_div]
    ring_nf
  rw [h₁,h₂,B.pair_lift H i hr he] at hu
  apply mul_left_cancel₀ (i.flux_ne H)
  rw [mul_zero]
  rw [mul_add,add_comm]
  rw [show i.flux * (Real.exp (-i.rate*T) / (i.rate+r)) =
    Real.exp (-i.rate*T) * (i.flux / (i.rate+r)) by ring]
  exact hu

end Lift

theorem control_moments (H : Medium L a c h) (hr : 0 < r) (B : Lift L a c h r)
    (hp : ∀ i : Level L a c h, 0 < i.energy) (hC : 0 ≤ C)
    (hb : cost L a c h T ≤ ENNReal.ofReal C) :
    ∃ f : Data T, ‖f‖ ≤ C * Real.sqrt L ∧ ∀ i : Level L a c h,
      (∫ t, f (T-t) * Real.exp (-i.rate*t) ∂dx T) + Real.exp (-i.rate*T) / (i.rate+r) = 0 := by
  obtain ⟨ℓ,hℓ,he⟩ := (modal_linear L a c h T).extend hC
    ((observed_iff H.hL H.ha hC).mp hb) (B.data H)
  obtain ⟨f,hf,hg⟩ := represent ℓ
  have ht : TerminalZero L a c h T (B.data H) f := by
    refine (terminal_pair_iff H.hL H.ha).mpr fun p q hq => ?_
    rw [hg]
    exact he p q hq
  exact ⟨f,(hf.trans_le hℓ).trans (mul_le_mul_of_nonneg_left (B.data_norm H) hC),
    fun i => B.moment H ht i hr (hp i)⟩

end BoundaryControl.Proof.Spectrum
