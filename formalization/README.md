# Lean formalization of Theorem 1.1

The sole target is [`BoundaryControl.uniform_boundary_control`](Solution.lean), matching the independently reviewed [Challenge](Challenge.lean) (an intentionally unproved comparison-side declaration). The formal proof retains the original real interval, Dirichlet control, smooth stationary drift and reaction, unweighted L² norm, and extended cost conventions. The [proof map](PROOF-MAP.tsv) identifies the definitions and necessary proof components.

The local proof contains no placeholder in its proof dependency closure and uses only `propext`, `Classical.choice`, and `Quot.sound`. The handoff verified 403 proof modules, native replay, and incremental second-kernel Lean4Lean checks of 5,108 local logical declarations. The unmodified installed Lake comparator and axiom check also passed on the frozen proof and challenge declaration records. This is not a claim of successful protected official verification or registry acceptance.

## Reproduction

Lean 4.36.0 and Mathlib are pinned in the toolchain and manifest. In this directory:

```sh
lake exe cache get
lake build Solution Challenge
lake env lean checks/Target.lean
```

The comparison-side Challenge intentionally produces a placeholder warning. The proof-side Solution is closed and does not import Challenge. The official GitHub Actions workflow uses the pinned PalomarSubmission verifier with the exact comparator configuration and full verification profile. Its current status is shown in the repository README. Only Theorem 1.1 is targeted; the other paper results are not claimed to be formally verified.
