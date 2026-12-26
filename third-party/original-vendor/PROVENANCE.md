# Reused formalization

The two files under `quartic/` are verbatim copies of Haibo Lu’s
`formalization/lean/PlanarDynamics/FirstReturn.lean` and
`formalization/companion/SmoothFirstReturn.lean`, licensed under Apache-2.0.
The latter imports the smooth ODE-dependence and physical Floquet/isolation
development. The combined SHA-256 manifest covers both copies, the quartic
license and its verbatim Lean 4.36 compatibility patch. [Quartic source at 73b99b9](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/tree/73b99b9b0e9de810eb5eb2ce2385637cd2f86519/formalization)

The check script retrieves the original Apache-2.0 AscendFoam source at
`45c42d03ac134216ecc9f448831e73edfd129331`, preserves its LICENSE, applies
the compatibility patch, and verifies the patched Lean source tree before
building the imported modules. The physical predicates reside in
`lean/Hilbert16/Target.lean`. The local axis adapters use
`finiteIntervalGluing`, `closedOrbitExtension`, `smoothFlightReconstruction`,
`smoothTransverseHit`, `returnMultiplierIdentity` and `floquetOrbitBridge`.
The module-wide axiom audit follows the quartic companion's TrustAudit.
[Upstream source](https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/tree/45c42d03ac134216ecc9f448831e73edfd129331)

The project and both reused developments share Lean 4.36.0 and mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The root Lake manifest
records all transitive revisions. [Mathlib pin](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
