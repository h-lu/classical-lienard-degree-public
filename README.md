# Hyperbolic limit cycles of classical Liénard systems at exact degree

The system is

$$
\dot x = y - F(x), \qquad \dot y = -x, \qquad F(0)=0.
$$

For x′ = y − F(x), y′ = −x, fix the exact degree n of the polynomial F with F(0) = 0. For each n ≥ 14 a nonempty open set in the full n-dimensional real coefficient space contains a rational vector and consists of fields with at least ⌈(7n − 48)/2⌉ geometrically distinct hyperbolic limit cycles. The lower limit of the exact-degree hyperbolic supremum divided by n is at least 7/2. At degrees 8, 10, 11, 12 and 13, the octic construction gives nonempty open families with at least 9, 10, 15, 18 and 22 cycles, respectively.

The source is [Haibo Lu, *Relative return gaps and a 7/2 asymptotic lower bound for hyperbolic limit cycles in classical Liénard systems*](https://doi.org/10.5281/zenodo.24517779).
Theorem 1.1 and Corollary 1.2 of the main article. Other results and the low-degree supplement, including its separate degree-12 bound of 19, are outside the scope.

## Exact degree and geometric orbits

The primitive has terms indexed by 1 through n. Lower coefficients may
vanish. The ratio uses the supremum for degree exactly n. The degree of the
damping polynomial is n − 1. The proof uses relative return gaps to keep
earlier cycles and insert new ones at separated scales. The two parity
families gain seven cycles per two degrees.

| Paper | Compared statement | Original proof |
| --- | --- | --- |
| Theorem 1.1 | `LienardDegree.theorem_1_1` | `ClassicalLienard.main_theorem` |
| Corollary 1.2 | `LienardDegree.corollary_1_2` | `ClassicalLienard.octic_low_degrees` |

Both proofs are in [MainTheorem.lean](ClassicalLienard/MainTheorem.lean).
[Coefficients.lean](ClassicalLienard/Coefficients.lean) gives the coefficient
space, the physical orbit expansion and a rational member of the very same
open set. [Counts.lean](ClassicalLienard/Counts.lean) gives the ceiling,
supremum and lower-limit argument. The natural ceiling agrees with the
usual integer ceiling for n ≥ 14. In the corollary each degree has its own
open family.

## Reading the statement

[Challenge.lean](Challenge.lean) uses Mathlib and gives all definitions.
A label denotes the image of an entire, nonconstant solution with positive
period. Injectivity distinguishes images regardless of phase. Isolation
excludes other periodic orbit images contained in an open neighborhood.
For this field the divergence is −F′(x). Its integral around the orbit
is nonzero exactly when the exponential of that integral differs from one.
The connection to physical time and the exact field is visible in
[Field.lean](SparseLienard/Field.lean),
[ClassicalDivergence.lean](SparseLienard/ClassicalDivergence.lean) and
[ClassicalRealization.lean](SparseLienard/ClassicalRealization.lean).
Suprema take sizes of finite families in a single field, with infinity
allowed. Each family is simultaneous even when different parameter vectors
give different families.

## Building and comparing

With Lean 4.36.0 and the packages in lake-manifest.json, build both modules
and compare [Solution.lean](Solution.lean) with the Challenge. The standard
comparator command requires Linux with a working Bubblewrap installation.
Use an isolated working copy with the locked Mathlib dependencies available.

```sh
lake build Challenge Solution
lake comparator --config comparator.json
```

Only the compared Challenge statements have deliberate proof holes.
The proof development has no pending holes. The [configuration](comparator.json)
lists the complete targets and permits only propext, Quot.sound and
Classical.choice. The commands above cover compilation and Lean's comparison.
The registry conducts its own independent kernel checks and mechanical review.
See [PROVENANCE.md](PROVENANCE.md) for the exact sources, retained licenses
and changes, and [formalization.yaml](formalization.yaml) for scope and credit.
