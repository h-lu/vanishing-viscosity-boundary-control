module

public import Solution.Cauchy
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The triangular contour through d. Its oblique sides and the closing vertical segment are ordinary interval integrals. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl.Proof.Contour

open Complex
open HalfLine Spectrum

variable {d E R T t h : ℝ} {u p z : ℂ} {f g : ℂ → ℂ}

def path (p u : ℂ) (t : ℝ) := p + u*t

def arc (p u : ℂ) (a b : ℝ) (f : ℂ → ℂ) := ∫ t in a..b, u * f (path p u t)

def wing (d R : ℝ) (f : ℂ → ℂ) :=
  arc d (1+I) 0 R f - arc d (1-I) 0 R f

def wall (d R : ℝ) (f : ℂ → ℂ) := arc (↑(d+R)) I (-R) R f

def loop (d R : ℝ) (f : ℂ → ℂ) := wing d R f - wall d R f

theorem path_deriv (p u : ℂ) (t : ℝ) : HasDerivAt (path p u) u t := by
  simpa only [ofReal_one,mul_one] using! (((hasDerivAt_id' t).ofReal_comp.const_mul u).const_add p)

theorem path_cont (p u : ℂ) : Continuous (path p u) := by unfold path; fun_prop

theorem upper (hd : 0 < d) (ht : 0 ≤ t) : Ray d t (path d (1+I) t) := by
  refine ⟨hd,ht,?_,?_⟩ <;> simp [path,abs_of_nonneg ht]

theorem lower (hd : 0 < d) (ht : 0 ≤ t) : Ray d t (path d (1-I) t) := by
  refine ⟨hd,ht,?_,?_⟩ <;> simp [path,abs_of_nonneg ht]

theorem path_pos (hE : d < E) (r : Ray d t z) :
    (↑E:ℂ) - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases eq_or_ne t 0 with he|he
  · left
    simp [r.re,he,hE]
  · right
    simp only [sub_im,ofReal_im,zero_sub,neg_ne_zero]
    exact abs_ne_zero.mp (r.im.symm ▸ he)

theorem vertical_pos (hr : E < d+R) (t : ℝ) :
    -(↑E - path (↑(d+R)) I t) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  simp [path,hr]

theorem arc_integrable {a b : ℝ} (hf : Continuous f)
    (hn : ∀ t ∈ uIcc a b, (E:ℂ) ≠ path p u t) :
    IntervalIntegrable (fun t => u * (f (path p u t) / ((E:ℂ) - path p u t))) volume a b := by
  exact ContinuousOn.intervalIntegrable (continuousOn_const.mul
    ((hf.comp (path_cont p u)).continuousOn.div
      (continuousOn_const.sub (path_cont p u).continuousOn) (fun t ht => sub_ne_zero.mpr (hn t ht))))

theorem arc_formula {a b : ℝ} {σ : ℂ} (hf : Differentiable ℂ f)
    (hg : ∀ w, HasDerivAt g (dslope f (↑E) w) w)
    (hc : ∀ t ∈ uIcc a b, σ * (↑E - path p u t) ∈ slitPlane) :
    arc p u a b (fun z => f z / (↑E-z)) =
      (-g (path p u b) - f E * log (σ * (↑E - path p u b))) -
      (-g (path p u a) - f E * log (σ * (↑E - path p u a))) := by
  have hn (t : ℝ) (ht : t ∈ uIcc a b) : (E:ℂ) ≠ path p u t :=
    sub_ne_zero.mp (right_ne_zero_of_mul (slitPlane_ne_zero (hc _ ht)))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -g (path p u t) - f E * log (σ * (↑E - path p u t))) ?_
    (arc_integrable hf.continuous hn)
  intro t ht
  have hs := left_ne_zero_of_mul (slitPlane_ne_zero (hc t ht))
  have hne := hn t ht
  have ht' := path_deriv p u t
  have hd := ((hg _).comp t ht').neg.sub
    ((((ht'.const_sub (↑E:ℂ)).const_mul σ).clog_real (hc _ ht)).const_mul (f E))
  convert hd using 1
  · rfl
  rw [dslope_of_ne _ hne.symm,slope_def_field,← neg_sub (↑E:ℂ) (path p u t)]
  have := sub_ne_zero.mpr hne
  field_simp
  ring


theorem path_end (d R : ℝ) : path (↑(d+R)) I R = path d (1+I) R ∧
    path (↑(d+R)) I (-R) = path d (1-I) R := by
  simp only [path,ofReal_add,ofReal_neg]
  constructor <;> ring

theorem jump_upper (h : 0 < z.im) :
    log (-z) = log z - Real.pi * I := by
  rw [log,log,norm_neg,arg_neg_eq_arg_sub_pi_of_im_pos h,ofReal_sub]
  ring

theorem jump_lower (h : z.im < 0) :
    log (-z) = log z + Real.pi * I := by
  rw [log,log,norm_neg,arg_neg_eq_arg_add_pi_of_im_neg h,ofReal_add]
  ring

def residue : ℂ := 2 * Real.pi * I

theorem loop_formula (hd : 0 < d) (he : d < E) (hr : E < d+R)
    (hf : Differentiable ℂ f) :
    loop d R (fun z => f z / (↑E-z)) = residue * f E := by
  have hs : Differentiable ℂ (dslope f (↑E)) := fun w =>
    ((hf.analyticAt w).dslope _).differentiableAt
  obtain ⟨g,hg⟩ := hs.isExactOn_univ
  have hg' (z : ℂ) := hg z (mem_univ z)
  have hR : 0 < R := by linarith
  have ht (t : ℝ) (ht : t ∈ uIcc 0 R) : 0 ≤ t := by rw [uIcc_of_le hR.le] at ht; exact ht.1
  have ha := arc_formula (a := 0) (b := R) (p := d) (u := 1+I) (σ := 1) hf hg'
    (fun t h => by rw [one_mul]; exact path_pos he (upper hd (ht t h)))
  have hb := arc_formula (a := 0) (b := R) (p := d) (u := 1-I) (σ := 1) hf hg'
    (fun t h => by rw [one_mul]; exact path_pos he (lower hd (ht t h)))
  have hc := arc_formula (a := -R) (b := R) (p := ↑(d+R)) (u := I) (σ := -1) hf hg'
    (fun t _ => by rw [neg_one_mul]; exact vertical_pos hr t)
  have hup : (0:ℝ) < (path d (1+I) R - ↑E).im := by simp [path,hR]
  have hlo : (path d (1-I) R - ↑E).im < 0 := by simp [path,hR]
  have h₀ (u : ℂ) : path d u 0 = ↑d := by simp [path]
  rw [loop,wing,wall,ha,hb,hc,(path_end d R).1,(path_end d R).2,h₀,h₀]
  simp only [one_mul,neg_one_mul,neg_sub]
  rw [← neg_sub (path d (1+I) R) (↑E),← neg_sub (path d (1-I) R) (↑E),
    jump_upper hup,jump_lower hlo,residue]
  ring

end BoundaryControl.Proof.Contour
