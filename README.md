# Classical Liénard systems: a 7/2 lower bound for hyperbolic limit cycles

[![Lean proofs (latest manual run on main)](https://github.com/h-lu/classical-lienard-degree-public/actions/workflows/lean.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/h-lu/classical-lienard-degree-public/actions/workflows/lean.yml?query=branch%3Amain+event%3Aworkflow_dispatch)

**Formalization scope:** Theorem 1.1 and Corollary 1.2 passed the official proof-only preflight at its historical exact revision; the main branch manual CI badge is separate. [Official run](https://github.com/h-lu/classical-lienard-degree-public/actions/runs/51924535312).

**Haibo Lu** · Shanghai Institute of Technology · [ORCID](https://orcid.org/0000-0000-2717-5968)

[**Read the preprint (PDF)**](main.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24517779) · [Lean 4 proof](formalization/) · [GitHub release v1.0.0](https://github.com/h-lu/classical-lienard-degree-public/releases/tag/v1.0.0)

This repository accompanies *Relative return gaps and a 7/2 asymptotic lower bound for hyperbolic limit cycles in classical Liénard systems*. It includes the preprint, supplementary low-degree results, numerical certificates, and a Lean 4 formalization of the main theorem.

## Main theorem

For every integer $n\ge14$, a nonempty open subset of exact-degree-$n$ classical Lienard systems has at least $\lceil(7n-48)/2\rceil$ distinct hyperbolic limit cycles **in each system**. The open set contains rational coefficient vectors. The asymptotic lower bound per degree is $7/2$ in the liminf.

```math
\dot{x}=y-F(x),\qquad \dot{y}=-x,\qquad F(x)=\sum_{j=1}^{n}a_jx^j,\quad a_n\ne0.
```

The budget is the exact degree of $F$; the damping polynomial $F'$ has degree $n-1$. A hyperbolic limit cycle has a transverse return multiplier different from one.

### Low degrees and the degree-twelve results

The following are the lower bounds proved in the article and its supplement. See Table 1 of the article for the separate published and preprint comparisons, proof locations, and the type of evidence used in each column.

| Exact degree of F | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Coexisting hyperbolic cycles, at least | 2 | 6 | 7 | 9 | 10 | 14 | 15 | 19 | 22 |

- **Corollary 1.2** isolates the octic construction: it yields 18 cycles at degree 12. **Supplement Theorem S1.1** uses a separate construction and raises the degree-12 lower bound to 19.
- **The 19-cycle theorem** combines finite enclosures with analytic matching, simultaneous parameter choice, and hyperbolicity. It is an existence result on an open degree-12 coefficient set.
- **The fixed rational certificates are separate.** Supplement Proposition SB.1 proves at least six hyperbolic cycles for a specified rational field. Supplement Remark SA.1 gives five in the weak full-return domain for a different specified field.

## What the construction uses

The proof compares return heights after reflecting one half-plane and reversing time there. Section 3 gives a relative-gap estimate; Sections 4–5 use shallow wells and higher-degree terms to create new sign changes and close the corresponding returns on separated scales. The finite checks verify such inputs as sign tables, shooting and entrance enclosures, and fixed-field divergence bounds. They complement the analytic arguments that match the parameters and turn the signs into simultaneous hyperbolic cycles.

## Read, download, and reproduce

| File or guide | Start here for |
| --- | --- |
| [Article PDF](main.pdf) | Theorem 1.1, Corollary 1.2, literature comparison, and the construction |
| [Electronic supplement PDF](low-degree-supplement.pdf) | Low-degree proofs and the specified rational fields |
| [Mechanism note](MECHANISM.md) | Hypotheses, degree cost, and limits of the relative-gap estimate |
| [Certificate index](CERTIFICATE-INDEX.md) | Which exact input, program, and transcript supports each claim |
| [Editable source archive](source-reproduction.tar.gz) · [SHA-256](source-reproduction.tar.gz.sha256) | A self-contained copy of both TeX sources and the reproduction files |
| [Standalone certificate archive](source/certificates.tar.gz) · [Replay guide](source/REPLAY-GUIDE.md) | The finite checks without rebuilding the PDFs |

To check the downloaded archive, build both PDFs, and replay the certificates:

```bash
sha256sum -c source-reproduction.tar.gz.sha256
tar -xzf source-reproduction.tar.gz
cd classical-lienard-degree
./reproduce.sh
```

The same `./reproduce.sh` works at the root of a Git clone. It verifies the scientific inventory, builds the article and supplement, regenerates the certificate archive, and compares four replay transcripts. See [build instructions](source/BUILD.md) for prerequisites and the reference TeX version. Other TeX distributions can change PDF bytes without changing the mathematical output.

## Verify the main theorem in Lean 4

[Read the Lean statement and replay instructions](formalization/README.md) · [Open the proof of Theorem 1.1](formalization/ClassicalLienard/MainTheorem.lean)

```sh
bash formalization/check.sh
```

The Lean proof covers the general exact-degree main theorem, not every result in the preprint and electronic supplement. For GitHub verification, open [Lean proofs](https://github.com/h-lu/classical-lienard-degree-public/actions/workflows/lean.yml) and choose **Run workflow**. No push, pull request or merge starts the proof check.



## Citation and reuse

Lu, Haibo (2026). *Relative return gaps and a 7/2 asymptotic lower bound for hyperbolic limit cycles in classical Liénard systems*. Zenodo. [doi:10.5281/zenodo.24517779](https://doi.org/10.5281/zenodo.24517779). Machine-readable metadata: [CITATION.cff](CITATION.cff). Cite the Zenodo DOI for the preprint and the release tag when referring to a particular GitHub snapshot.

The article, electronic supplement, original certificate inputs and outputs, and original reproducibility source mirror the public Zenodo package under [CC BY 4.0](LICENSE). External dependencies retain their own licenses.

**Keywords:** classical Lienard equation; hyperbolic limit cycles; planar polynomial vector fields; exact degree; return maps; Lean 4 formalization.
