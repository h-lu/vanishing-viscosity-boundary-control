# Uniform boundary control times and critical costs for transport with vanishing viscosity

[![Lean formal verification](https://github.com/h-lu/vanishing-viscosity-boundary-control/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/vanishing-viscosity-boundary-control/actions/runs/52760143148)

**Formalization scope:** Theorem 1.1 passed official verification; the Airy profile and other finer paper results are outside the current formalization. [official run](https://github.com/h-lu/vanishing-viscosity-boundary-control/actions/runs/52760143148).

**Haibo Lu · Shanghai Institute of Technology**  
[Read the preprint (47 pages)](Boundary.pdf) · [Standalone LaTeX](manuscript.tex) · [Modular source](paper/main.tex) · [Source and reproduction archive](artifacts/Boundary-source.zip) · [Paper license](PAPER-LICENSE.md)
**Public archives:** [Hexagon 2612.11743v1](https://hexagonmath.org/2612.11743v1) · [Zenodo](https://doi.org/10.5281/zenodo.25772969)




## Problem and significance

On a fixed interval $0<x<L$, consider the transport-diffusion equation

$$
y_t+a(x)y_x+c(x)y=h y_{xx},\qquad h>0,
$$

with real smooth stationary coefficients independent of $h$, a Dirichlet control at the left endpoint, and homogeneous Dirichlet data at the right endpoint. Let $C_h(T)$ be the worst-case minimum $L^2(0,T)$ **norm** of a null control over unit-norm initial data, with the terminal condition interpreted by transposition. The question is the precise time beyond which the costs remain uniformly bounded as viscosity tends to zero, including what happens at equality.

The constant-drift problem originates in Coron–Guerrero. The constant-drift times were determined by Koike–Laheurte, who left boundedness at positive-drift equality open in the cited version ([arXiv:2609.35355v1, p. 5](https://arxiv.org/pdf/2609.35355v1#page=5)). Laurent–Léautaud established qualitative bounds and the obstruction when the drift has zeros ([arXiv:2203.03266v2](https://arxiv.org/abs/2203.03266v2)).

## Main results

Write $p=|a|/2$, $V=p^2$, $m=\min V$, $v=V(L)$, and $\tau=\int_0^L p(x)^{-1}\,dx$ for a nonvanishing drift.

- **Sharp uniform time.** A finite uniform null-control time exists exactly when the drift has no zero on the closed interval. Every finite least time is attained. Costs grow exponentially strictly below it and decay exponentially strictly above it.
- **Positive drift.** The least uniform time is $T_{\rm u}=\tau$, twice the inviscid transit time. A truncated Airy transform gives a strictly positive limiting norm at equality and a transition profile on the viscosity scale $h^{2/3}$.
- **Negative drift.** Let $P=\int_0^L p$, $A(E)=\int_0^L\sqrt{V+E}$, and $d(E)=\int_{b(E)}^L\sqrt{V-E}$, where $b(E)$ is the last point with $V\le E$. Then

$$
T_* = \max_{m\le E\le v}\frac{P+A(E)-2d(E)}{E}.
$$

The critical limit is positive exactly when the maximizing set has positive Lebesgue measure. Every nonempty compact subset of $[47/50,1]$ can arise as the maximizing set of a smooth negative-drift example. The paper derives the $h$-scale relative critical cost and the associated control profiles.
- **Logarithmic rate.** The paper computes the limit of $h\log C_h(T)$ at every positive time, including drifts with zeros or sign changes, with the sign at the uncontrolled endpoint determining the two formulas.

## Scope and proof

The claims concern a fixed one-dimensional interval, smooth stationary coefficients, unweighted $L^2$ costs and the indicated Dirichlet boundary configuration. In the critical negative-drift relative formula the admissible cutoff is fixed, and more explicit local power laws require the local hypotheses stated in the paper. There is no claim of a relative prefactor at every time or a general higher-dimensional/time-dependent classification.

The analytic proof combines moment methods, an exact operator formula, semiclassical boundary spectral estimates, Airy asymptotics and an energy variational rule. Finite ball-arithmetic enclosures in Appendix B certify the indicated numerical intervals under the stated arithmetic assumptions; ordinary floating-point diagnostics are consistency checks only. The article has not been independently certified by an external journal. Theorem 1.1 now has a closed Lean proof; other paper results are outside the current formalization scope.

## Lean formalization

[Theorem 1.1](formalization/Solution.lean) is formalized in Lean 4.36.0, with the [exact reviewed challenge](formalization/Challenge.lean), [definition and proof map](formalization/PROOF-MAP.tsv), and [reproduction guide](formalization/README.md). Local checks cover 403 proof modules and 5,108 local logical declarations replayed with Lean4Lean. The installed Lake comparator and standard-axiom check passed on the original records. The badge above reports the independent official workflow status, not a registry registration. The Lean source is [Apache-2.0](LICENSE); the article retains [CC BY 4.0](PAPER-LICENSE.md).

## Reproduce the materials

With Python 3, the pinned packages in requirements.txt, and pdfLaTeX (including TikZ) available:

```sh
python3 -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
bash build.sh
python3 -B checks/reflection.py
python3 -B checks/figure.py
python3 -B checks/audit_decimals.py
```

The manuscript compiles offline. Additional original numerical programs include [Airy operator enclosures](checks/airy_enclosure.py), [finite costs](checks/finite_cost.py), and [contact-design diagnostics](checks/design.py). Their recorded outputs are in [verification/](verification/). Some computations may take substantial time. The proofs do not assume these numerical checks establish continuum estimates.

## Citation

Haibo Lu, *Uniform boundary control times and critical costs for transport with vanishing viscosity*, preprint, December 2026. Shanghai Institute of Technology. See the [paper license](PAPER-LICENSE.md) and [AI-use statement in the paper](Boundary.pdf).
