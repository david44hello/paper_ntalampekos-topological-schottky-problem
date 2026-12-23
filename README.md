# Ntalampekos's (2026) topological Schottky problem has a negative answer

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/IKBXL.AIJPJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25551212  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24983270  
**Preprint (Hexagon):** https://hexagonmath.org/2612.00831

[Read the paper](paper/Goel_Ntalampekos_topological_Schottky_problem_v3.pdf) · [LaTeX source](paper/Goel_Ntalampekos_topological_Schottky_problem_v3.tex)

## Abstract

We answer Ntalampekos's (2026) topological Schottky problem in the negative. Three elementary necessary conditions—pairwise closures meet in at most one point, no three closures share a point, and diameters shrink to zero—do not suffice for a sphere homeomorphism to map the complement of disjoint Jordan regions onto a Schottky set (the complement of pairwise disjoint open round disks on the sphere). Counterexamples already occur for infinite null families whose contact components are finite paths of degree at most two (governed by an exact harmonic-series threshold), as well as for infinite binary trees and topological gaskets. We establish universal discrete-modulus obstructions on countably accumulating graphs, characterize finitely-ended planar triangulations and Apollonian gaskets via vertex extremal length, prove a sharp topological divide between countable and Cantor accumulation sets, and extend Whyburn's (1958) theorem to vanishing-diameter finite touching clusters and infinite contact stars. A complete topological characterization of Schottky sets remains open.

## Contents

- `paper/Goel_Ntalampekos_topological_Schottky_problem_v3.pdf` — preprint PDF (`v3`, 30 pages).
- `paper/Goel_Ntalampekos_topological_Schottky_problem_v3.tex` — LaTeX source (`v3`).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_ntalampekos-topological-schottky-problem/tree/v2.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000046&version=1 ). The one checked statement (the equivalence in Theorem 1.1 for the rows of ellipses: a homeomorphism of the sphere maps the complement of the ellipses onto a Schottky set exactly when the reciprocal row sizes have a finite sum) is proved unconditionally using only Lean's three standard axioms. The other theorems are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in the files of the folder at tag `v2.02`.

## Rights

All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.02` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:48:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:13:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
