# Lean formalization

This development proves the six frozen principal statements of the 43-page Smale–Pugh polynomial Abel paper (Haibo Lu, Shanghai Institute of Technology), [Zenodo](https://doi.org/10.5281/zenodo.25700145) / [Hexagon](https://hexagonmath.org/2612.09712v1). The paper and 5-page supplement remain unchanged.

## Scope

| Lean declaration in Solution.lean | Mathematical result |
| --- | --- |
| `SmalePugh.theorem11` | Unconditional comparison with planar Hilbert numbers, including infinite counts |
| `SmalePugh.corollary12` | Finite attained supremum for fixed degree, explicitly conditional on `PlanarUniformity` |
| `SmalePugh.theorem13` | Superpolynomial growth with either coefficient prescribed as a sign-changing polynomial |
| `SmalePugh.theorem14` | Two amplitude scales in the same normalized polynomial pair |
| `SmalePugh.theorem15` | Rational cubic sign-count examples, degrees 3–12 lower bound and local multiplicity bounds |
| `SmalePugh.theorem16` | Exact maximum nine in a specified open neighborhood of a cubic center, on the full real return domain; not a global cubic upper bound |

All six main statements are proved on their exact independent comparison types, with the three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Six full local exports passed LeanChecker, Con-Ron verified mode and NanoDa. 72/198 recorded auxiliary interfaces were individually proved; the remaining 126 are not claimed to be individually formalized. The principal proofs do not depend on unresolved interfaces. The reported elaboration issue in the unused auxiliary `ComplexAgreement` is retained in the frozen source and is explicitly excluded from the proved count; actual extension uses the separate `Proof.path_compatibility` theorem with a genuine real-to-complex equality.

[Exact target types](verification/types) · [Axiom audit](verification/axioms.txt) · [Export hashes and checker results](verification/roots.tsv) · [Auxiliary status](verification/support-status.tsv) · [Replay records](verification/replay-logs). Original large exports are preserved privately and not included. Absolute machine-specific paths have been removed from the public logs. The verified Solution's historical comment was corrected; the mathematical source and all proof terms are unchanged.

The [official protected workflow](https://github.com/h-lu/smale-pugh-polynomial-abel-growth/actions/runs/52317592276) passed all six independent checks at the verified source commit `06a2f20f1bcb9e3dce403fe87eca3f0b1ebe5912`; both Con-Ron and NanoDa accepted every group, with zero errors and warnings. Palomar registry listing remains pending.

## Build

Pinned Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Solution.lean
```

The six intentional placeholders in `Challenge.lean` are comparison-side statements only. The complete comparison configuration is [comparator.json](comparator.json); each exact principal root is also listed in the individual [comparators](comparators/). Original Lean code is Apache-2.0; see [NOTICE](NOTICE).
