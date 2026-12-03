# Lean 4 proof of the classical Liénard exact-degree lower bound

The Lean declaration [`ClassicalLienard.main_theorem`](ClassicalLienard/MainTheorem.lean) formalizes Theorem 1.1 of the [preprint](../main.pdf). It has no extra hypotheses. For every integer n ≥ 14, a nonempty open set in the full real coefficient space consists of exact-degree-n systems with at least ⌈(7n − 48)/2⌉ geometrically distinct hyperbolic limit cycles in the same field. The set contains a rational coefficient vector. The exact-degree hyperbolic count satisfies liminf Hₕᵧₚ(n)/n ≥ 7/2.

| What to find | Lean entry point |
| --- | --- |
| Main theorem and the two parity families | [MainTheorem.lean](ClassicalLienard/MainTheorem.lean) |
| Statement, ceiling count and exact-degree supremum | [Counts.lean](ClassicalLienard/Counts.lean) |
| Full coefficient space, rational density and persistence | [Coefficients.lean](ClassicalLienard/Coefficients.lean) |
| Physical returns and hyperbolicity | [Returns.lean](ClassicalLienard/Returns.lean) |
| Checks of the transitive axiom dependencies | [Audit.lean](Audit.lean) |

The statement was independently compared with the fixed 34-page manuscript. The proof concerns actual isolated periodic trajectories with a nonunit transverse multiplier. It is not a certification of every proposition, example, or supplement in the archive. The named corollary for the octic low-degree construction also has a Lean proof.

## Replay

From a fresh clone on x86-64 Linux with [Elan](https://github.com/leanprover/elan), Git, curl, patch, Python 3 and standard GNU utilities:

```sh
bash formalization/check.sh
```

The script checks the released PDF fingerprint; fetches the pinned public dependency sources; builds with Lean 4.36.0; audits the project's declarations for unapproved axioms; and replays each project module with the Lean kernel checker. The only axioms permitted by the audit are `propext`, `Classical.choice` and `Quot.sound`. The first run downloads the Mathlib cache. GitHub Actions runs only when manually dispatched.

The build reuses return-map tools from the [public sparse Liénard formalization at the v1.0.2 commit](https://github.com/h-lu/sparse-lienard-limit-cycles-public/tree/4e9ba4e92903b9da9080b82d56e260a2eeecbe8e/formalization), not that paper's final main theorem. Its [dependency provenance and licenses](https://github.com/h-lu/sparse-lienard-limit-cycles-public/blob/v1.0.2/formalization/vendor/PROVENANCE.md) remain unchanged. No private checkout or local file is required.
