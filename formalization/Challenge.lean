module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# One-sided Dirichlet control as viscosity vanishes

Statement candidate for Theorem 1.1 of Haibo Lu, *Uniform boundary control times
and critical costs for transport with vanishing viscosity* (December 2026).
The equation is yₜ + a(x)yₓ + c(x)y = h yₓₓ on (0,T) × (0,L), with y(0) = y₀,
y(t,0) = f(t), y(t,L) = 0. The cost uses the paper's terminal test (2.3).
All unknowns and pairings are real. The sole theorem below is unproved.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology ContDiff

set_option autoImplicit false

namespace BoundaryControl

/-- Lebesgue measure on the open interval (0,r), as a restriction on ℝ. -/
def dx (r : ℝ) : Measure ℝ := volume.restrict (Ioo 0 r)

/-- Real unweighted L²(0,r), with functions identified almost everywhere. -/
abbrev Data (r : ℝ) := Lp ℝ 2 (dx r)

/-- Half the absolute drift in (1.3). -/
def p (a : ℝ → ℝ) (x : ℝ) : ℝ := |a x| / 2

/-- The potential V in (1.3). -/
def V (a : ℝ → ℝ) (x : ℝ) : ℝ := p a x ^ 2

/-- Signed primitive used in the adjoint conjugation, normalized at 0. -/
def F (a : ℝ → ℝ) (x : ℝ) : ℝ := (∫ s in (0 : ℝ)..x, a s) / 2

/-- A real spatial mode in (2.1), with its amplitude absorbed into φ.
The zero function may occur as a zero summand. No sign restriction on E. -/
def Mode (L : ℝ) (a c : ℝ → ℝ) (h E : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc 0 L) ∧ φ 0 = 0 ∧ φ L = 0 ∧
  ∀ x ∈ Ioo 0 L,
    -(h ^ 2) * deriv (deriv φ) x + (V a x + h * (c x - deriv a x / 2)) * φ x = E * φ x

/-- Adjoint state z in forward elapsed time, for an arbitrary finite sum. -/
def adjoint {n : ℕ} (a : ℝ → ℝ) (h : ℝ) (E : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  Real.exp (-F a x / h) * ∑ j, Real.exp (-E j * t / h) * φ j x

/-- Observed left flux q = h zₓ(t,0) = h uₓ(t,0), with the interior derivative. -/
def flux {n : ℕ} (L h : ℝ) (E : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  h * ∑ j, Real.exp (-E j * t / h) * derivWithin (φ j) (Icc 0 L) 0

/-- Terminal state zero by transposition (2.3). Test every finite combination
of Dirichlet modes, with the same input f throughout. -/
def TerminalZero (L : ℝ) (a c : ℝ → ℝ) (h T : ℝ) (y₀ : Data L) (f : Data T) : Prop :=
  ∀ (n : ℕ) (E : Fin n → ℝ) (φ : Fin n → ℝ → ℝ), (∀ j, Mode L a c h (E j) (φ j)) →
    (∫ x, y₀ x * adjoint a h E φ T x ∂dx L) +
      (∫ t, f (T - t) * flux L h E φ t ∂dx T) = 0

/-- Backward test operator ψₜ + h ψₓₓ + (aψ)ₓ − cψ in the open cylinder. -/
def testOperator (a c : ℝ → ℝ) (h : ℝ) (ψ : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => ψ (s, x)) t + h * deriv (deriv (fun r => ψ (t, r))) x +
    deriv (fun r => a r * ψ (t, r)) x - c x * ψ (t, x)

/-- Spacetime weak form of (1.1) with zero terminal state. The test at time T
is free. Dirichlet test values remove the unknown boundary derivatives of y.
The given left trace contributes +h f ψₓ(t,0), the right trace contributes zero. -/
def WeakNullTrajectory (L : ℝ) (a c : ℝ → ℝ) (h T : ℝ) (y₀ : Data L) (f : Data T)
    (y : Lp ℝ 2 ((dx T).prod (dx L))) : Prop :=
  ∀ ψ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ (Icc 0 T ×ˢ Icc 0 L) →
    (∀ t ∈ Icc 0 T, ψ (t, 0) = 0 ∧ ψ (t, L) = 0) →
    (∫ tx, y tx * testOperator a c h ψ tx.1 tx.2 ∂(dx T).prod (dx L)) +
      (∫ x, y₀ x * ψ (0, x) ∂dx L) +
      (∫ t, h * f t * derivWithin (fun r => ψ (t, r)) (Icc 0 L) 0 ∂dx T) = 0

/-- Every initial state admits a control and a weak trajectory reaching zero.
The same control fulfills the paper's terminal identity. -/
def NullControllable (L : ℝ) (a c : ℝ → ℝ) (h T : ℝ) : Prop :=
  ∀ y₀ : Data L, ∃ f : Data T, TerminalZero L a c h T y₀ f ∧
    ∃ y, WeakNullTrajectory L a c h T y₀ f y

/-- The inner infimum in (1.2), with value +∞ when no control passes (2.3). -/
def leastNorm (L : ℝ) (a c : ℝ → ℝ) (h T : ℝ) (y₀ : Data L) : ℝ≥0∞ :=
  ⨅ f : Data T, ⨅ _ : TerminalZero L a c h T y₀ f, ENNReal.ofReal ‖f‖

/-- Worst minimum control norm on the closed unit ball, as in (1.2). -/
def cost (L : ℝ) (a c : ℝ → ℝ) (h T : ℝ) : ℝ≥0∞ :=
  ⨆ y₀ : Data L, ⨆ _ : ‖y₀‖ ≤ 1, leastNorm L a c h T y₀

/-- Infimum of the positive times with finite right limsup, allowing +∞. -/
def uniformTime (L : ℝ) (a c : ℝ → ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {T : ℝ | 0 < T ∧
    limsup (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) < ⊤})

/-- The value b at the first point of a forward characteristic. At positive
time s only genuine inflow is used. Corner points at time 0 may be discarded
in the almost-everywhere terminal condition. -/
def InflowDatum (L : ℝ) (a : ℝ → ℝ) (T : ℝ) (y₀ : Data L) (f : Data T)
    (s x b : ℝ) : Prop :=
  (s = 0 ∧ x ∈ Ioo 0 L ∧ b = y₀ x) ∨
  (0 < s ∧ x = 0 ∧ 0 < a 0 ∧ b = f s) ∨
  (0 < s ∧ x = L ∧ a L < 0 ∧ b = 0)

/-- Zero terminal value of the inviscid equation along characteristics.
At almost every terminal x there must be an actual trajectory from its
initial or inflow point, staying strictly inside after that point. -/
def InviscidTerminalZero (L : ℝ) (a c : ℝ → ℝ) (T : ℝ) (y₀ : Data L) (f : Data T) : Prop :=
  ∀ᵐ x ∂dx L, ∃ s ∈ Ico 0 T, ∃ (X : ℝ → ℝ) (b : ℝ),
    X T = x ∧ (∀ t ∈ Icc s T, HasDerivWithinAt X (a (X t)) (Icc s T) t) ∧
    (∀ t ∈ Ioc s T, X t ∈ Ioo 0 L) ∧ InflowDatum L a T y₀ f s (X s) b ∧
    Real.exp (-(∫ t in s..T, c (X t))) * b = 0

/-- Null controllability for pure transport with reaction and inflow data only. -/
def InviscidNullControllable (L : ℝ) (a c : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ y₀ : Data L, ∃ f : Data T, InviscidTerminalZero L a c T y₀ f

/-- Minimum potential on the closed interval, including both endpoints. -/
def m (L : ℝ) (a : ℝ → ℝ) : ℝ := sInf (V a '' Icc 0 L)

/-- Twice the transit time in (1.3). Inversion takes place in [0,+∞]. -/
def tau (L : ℝ) (a : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.ofReal (p a x))⁻¹ ∂dx L

/-- Unsigned action P = P(L) in (1.3). -/
def P (L : ℝ) (a : ℝ → ℝ) : ℝ := ∫ x, p a x ∂dx L

/-- Last allowed point b(E) of (1.4), used only for E ≥ m. -/
def lastAllowed (L : ℝ) (a : ℝ → ℝ) (E : ℝ) : ℝ :=
  sSup {x ∈ Icc 0 L | V a x ≤ E}

/-- Action d(E) on the last forbidden interval alone. -/
def d (L : ℝ) (a : ℝ → ℝ) (E : ℝ) : ℝ :=
  ∫ x in lastAllowed L a E..L, Real.sqrt (V a x - E)

/-- Action A(E) across the whole interval in (1.4). -/
def A (L : ℝ) (a : ℝ → ℝ) (E : ℝ) : ℝ := ∫ x, Real.sqrt (V a x + E) ∂dx L

/-- Numerator G in (1.5). -/
def G (L : ℝ) (a : ℝ → ℝ) (E : ℝ) : ℝ := P L a + A L a E - 2 * d L a E

/-- Values of G(E)/E on [m,v] for negative drift, with v = V(L). -/
def timeValues (L : ℝ) (a : ℝ → ℝ) : Set ℝ :=
  (fun E => G L a E / E) '' Icc (m L a) (V a L)

/-- Negative-drift time T_* in (1.5). Attainment is explicit in the theorem. -/
def starTime (L : ℝ) (a : ℝ → ℝ) : ℝ := sSup (timeValues L a)

/-- Maximizing energies Z in (1.5), including possible endpoint contacts. -/
def Z (L : ℝ) (a : ℝ → ℝ) : Set ℝ :=
  {E ∈ Icc (m L a) (V a L) | G L a E = starTime L a * E}

/-- Strict positivity of the drift on the entire closed interval. -/
def Positive (L : ℝ) (a : ℝ → ℝ) : Prop := ∀ x ∈ Icc 0 L, 0 < a x

/-- Strict negativity of the drift on the entire closed interval. -/
def Negative (L : ℝ) (a : ℝ → ℝ) : Prop := ∀ x ∈ Icc 0 L, a x < 0

/-- Fixed-time exponential law C_h(T) = exp((r + o(1))/h) in two-sided form.
This tests the extended cost itself, including any zero or infinite values. -/
def ExponentialRate (L : ℝ) (a c : ℝ → ℝ) (T r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ENNReal.ofReal (Real.exp ((r - ε) / h)) ≤ cost L a c h T ∧
    cost L a c h T ≤ ENNReal.ofReal (Real.exp ((r + ε) / h))

/-- Theorem 1.1 (thm:time), including (1.6). Coefficients are fixed before h
and T. The critical limit is evaluated at the finite uniform time itself. -/
theorem uniform_boundary_control (L : ℝ) (a c : ℝ → ℝ) (hL : 0 < L)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 L)) (hc : ContDiffOn ℝ ∞ c (Icc 0 L)) :
    (∀ h : ℝ, 0 < h → ∀ T : ℝ, 0 < T →
      NullControllable L a c h T ∧ cost L a c h T < ⊤) ∧
    (∀ T : ℝ, 0 < T →
      (InviscidNullControllable L a c T ↔ tau L a / 2 ≤ ENNReal.ofReal T)) ∧
    (m L a = 0 → uniformTime L a c = ⊤ ∧ tau L a = ⊤) ∧
    (Positive L a → uniformTime L a c = tau L a ∧ tau L a < ⊤) ∧
    (Negative L a →
      IsGreatest (timeValues L a) (starTime L a) ∧
      uniformTime L a c = ENNReal.ofReal (starTime L a) ∧
      ENNReal.ofReal (Real.sqrt 2) * tau L a ≤ uniformTime L a c) ∧
    (∀ T : ℝ, 0 < T → ENNReal.ofReal T < uniformTime L a c →
      ∃ r : ℝ, 0 < r ∧ ExponentialRate L a c T r) ∧
    (∀ T : ℝ, 0 < T → uniformTime L a c < ENNReal.ofReal T →
      ∃ r : ℝ, r < 0 ∧ ExponentialRate L a c T r) ∧
    (uniformTime L a c < ⊤ →
      ∃ T : ℝ, 0 < T ∧ uniformTime L a c = ENNReal.ofReal T ∧
      ∃ K : ℝ≥0∞, K < ⊤ ∧
        Tendsto (fun h => cost L a c h T) (𝓝[>] (0 : ℝ)) (𝓝 K) ∧
        (Positive L a → 0 < K) ∧ (Negative L a → (0 < K ↔ 0 < volume (Z L a)))) := by
  -- Statement candidate only. The principal proof is pending independent review.
  sorry

end BoundaryControl
