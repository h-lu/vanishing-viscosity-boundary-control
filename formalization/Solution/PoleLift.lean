module

public import Solution.PoleGauge

/-! The lift at energy r has exact moment h times the left flux divided by the energy difference. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Short

open Spectrum HalfLine
open scoped Classical
variable {L h r s t u v p₀ Ω T ε R M E : ℝ} {a c : ℝ → ℝ}
variable {S : Finset (Level L a c h)} {i j : Level L a c h}

variable {b f : ℝ → ℝ} {μ C x δ : ℝ}
variable {u₁ : Modes L a c h} {w : Level L a c h → ℝ}

variable {y : ℝ}

variable {k η θ U : ℝ}


structure PoleLift (L : ℝ) (a c : ℝ → ℝ) (h r k : ℝ) where
  ψ : ℝ → ℝ
  cont : ContinuousOn ψ (Icc 0 L)
  bound : ∀ x ∈ Icc 0 L, |ψ x| ≤ gauge (slower a (k*r)) h x
  moment : ∀ i : Level L a c h, pair L ψ i.φ = h*i.flux/(i.energy-r)

theorem pole_moment (H : Medium L b f h) (D : Lift L b f h 0)
    (he : ∀ x ∈ Icc 0 L, Q L b f h x = Q L a c h x - r)
    (i : Level L a c h) (hi : r < i.energy) :
    pair L D.ψ i.φ = h*i.flux/(i.energy-r) := by
  have hu : Mode L b f h (i.energy-r) i.φ := by
    refine ⟨i.smooth,i.left,i.right,fun t ht => ?_⟩
    have hh := he t (Ioo_subset_Icc_self ht)
    simp only [Q,W,derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hh
    rw [hh]
    linarith [i.mode.2.2.2 _ ht]
  have hg := green_formula H hu D.smooth
  have hf : form L b f h D.ψ i.φ = 0 := by
    let w := fun x => h^2 * (Spectrum.D L D.ψ x * i.φ x)
    have hc : ContinuousOn w (Icc 0 L) :=
      continuousOn_const.mul ((D_cont H.hL D.smooth).mul i.cont)
    rw [form,primitive H.hL hc (form_cont H D.smooth i.smooth)]
    · simp [w,i.left,i.right]
    intro x hx
    convert ((DD_at D.smooth hx).mul (D_at i.smooth hx)).const_mul (h^2) using 1
    linear_combination -i.φ x * D.ode x hx
  rw [form_symm,hf,pair_symm,D.left,D.right] at hg
  rw [eq_div_iff (sub_pos.mpr hi).ne',Level.flux]
  linarith

def compareReaction (L : ℝ) (a c b : ℝ → ℝ) (h r x : ℝ) :=
  (V a x-r-V b x)/h + (W L a c x - W L b (fun _ => 0) x)

theorem comparePotential (hh : 0 < h) (L : ℝ) (a c b : ℝ → ℝ) (r x : ℝ) :
    Q L b (compareReaction L a c b h r) h x = Q L a c h x-r := by
  unfold Q compareReaction W
  field_simp
  ring

theorem pole_exists (B : Band L a c 0) (hp : Positive L a) (hk : 1 < k)
    (hr : 0 < r) (hs : k^2*r ≤ (k-1)*2*m L a) (hr' : r < Band.gap L a 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (PoleLift L a c h r k) := by
  let b := slower a (k*r)
  have hb := slower_smooth B.ha hp (k*r)
  have hw := (W_smooth B.hL B.ha B.hc).sub
    (W_smooth B.hL hb (contDiffOn_const (c := (0:ℝ))))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), h*M < (k-1)*r/2 :=
    (continuous_id.mul continuous_const).continuousWithinAt.tendsto.eventually_lt_const
      (by simpa using half_pos (mul_pos (sub_pos.mpr hk) hr))
  have hv : ∀ᶠ h in 𝓝[>] (0:ℝ), h^2 < Band.gap L a 0 - r :=
    (continuous_id.pow 2).continuousWithinAt.tendsto.eventually_lt_const (by simpa using sub_pos.mpr hr')
  filter_upwards [hm,hv,gapped_eventually B] with h h₁ h₂ hG
  obtain ⟨G⟩ := hG
  let f := compareReaction L a c b h r
  have hf : ContDiffOn ℝ ∞ f (Icc 0 L) :=
    ((((V_smooth B.ha).sub contDiffOn_const).sub (V_smooth hb)).div_const _).add hw
  have H : Medium L b f h := ⟨B.hL,hb,hf,G.hh⟩
  have hc (x) (hx : x ∈ Icc 0 L) : 0 ≤ f x + 0 := by
    have hl := hM x hx
    rw [Real.norm_eq_abs] at hl
    have hn : M ≤ (V a x-r-V b x)/h := (le_div_iff₀' G.hh).mpr
      (h₁.le.trans (slower_gap B hp hk hr hs hx))
    change 0 ≤ (V a x-r-V b x)/h + (W L a c x-W L b (fun _ => 0) x) + 0
    linarith only [hn,(abs_le.mp hl).1]
  have he (x) : Q L b f h x = Q L a c h x - r := comparePotential G.hh _ _ _ _ _ _
  obtain ⟨D⟩ := lift_of_gap (r := 0) H hc (fun x hx => by
    rw [he]
    linarith [G.bound x hx])
  refine ⟨⟨D.ψ,D.smooth.continuousOn,fun x hx => ?_,fun i =>
    pole_moment H D (fun x _ => he x) i (hr'.trans_le (G.energy i))⟩⟩
  rw [abs_of_nonneg (D.bounds x hx).1]
  exact (D.bounds x hx).2

end BoundaryControl.Proof.Short
