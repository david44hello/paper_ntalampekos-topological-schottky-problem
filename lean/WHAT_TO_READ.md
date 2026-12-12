# The ellipse threshold and its proof

Version 1.10 · December 12, 2026 · Dave Goel

## The compared statement

[Theorem 1.1](https://doi.org/10.5281/zenodo.24983271) places Nₖ open ellipses in each row k ≥ 2. Their centers are ((2j−1)/(2Nₖ), 1/k) for 1 ≤ j ≤ Nₖ. Their horizontal and vertical semiaxes are 1/(2Nₖ) and 1/(4k(k+1)). The row sizes are positive integers tending to infinity. They need not increase monotonically.

The [independent statement](RegistryChallenge.lean) compares just the equivalence `Schottky.chains_threshold`. A homeomorphism of the whole sphere takes the complement of the union onto a Schottky set if and only if the series of reciprocals 1/Nₖ converges. The complement includes infinity and every ellipse boundary. A Schottky set is the complement of disjoint open round disks with distinct boundaries. In the complex plane with one point added at infinity, these disks can be ordinary open disks, exteriors of closed disks including infinity, or open half-planes. Lean row k corresponds to printed row k+2 and Lean column j to printed column j+1.

## Both directions

[Components](Schottky/Components.lean) recovers the individual complementary regions from the homeomorphism of residual sets. For [necessity](Schottky/Necessity.lean), the paper normalizes the image of infinity by a Möbius transformation. Lean instead chooses a compact part of the plane avoiding the preimage of infinity. Every sufficiently late row has a long chain inside it with uniformly separated image endpoints. The disk areas in that chart have finite sum. The triangle inequality and Cauchy–Schwarz force a cost of at least a fixed positive multiple of 1/Nₖ per such row.

For [sufficiency](Schottky/Sufficiency.lean), summable half-widths give disjoint target strips whose heights approach zero. One increasing homeomorphism of the vertical coordinate rounds every ellipse and respects their accumulation line. It extends to the whole sphere. [Threshold](Schottky/Threshold.lean) combines the implications.

## Supporting library and limits

The library proves the topological conditions and the finite path contacts. Row sizes k give the negative example for Problem 3.15. Row sizes k² give a positive example. The [claim map](CLAIM_MAP.tsv) and [correspondence notes](AUDIT_NOTES.md) distinguish these results and the other library theorems from the comparison.

- [Tree](Schottky/Tree.lean) proves the combinatorial part of Theorem 1.2. For positive integer subdivision lengths Lₖ indexed by depth k ≥ 1, the rooted vertex modulus equals the reciprocal of one plus the sum of Lₖ / 2ᵏ. This is zero for a divergent sum.
- [ChainModulus](Schottky/ChainModulus.lean) proves Theorem 1.5(a). One homeomorphism onto the unit sphere must send the given regions to pairwise disjoint open spherical caps. For disjoint compact endpoint sets, the finite contact-chain vertex modulus is at most 16/d², a finite bound, where d is the chordal distance between their images. Empty endpoint sets are allowed. The proof makes no claim of optimality for 16.

The scope excludes the circle-packing steps of Theorem 1.2, Theorem 1.3, Proposition 1.4, Theorem 1.5(b), Theorems 1.6–1.9 and Proposition A.1.

## Proof library checks

Lean 4.35.0 with the pinned Mathlib revision suffices. The solution and library use only `propext`, `Classical.choice` and `Quot.sound`. The fresh [check command](README.md#how-to-verify) built all proof modules and checked the 75 names selected in [PrintAxioms](PrintAxioms.lean), including the compared declaration. The independent statement contains one deliberate `sorry`. No proof in the solution or library uses it.

The 17 library modules, solution imports, axiom probe and build pins are unchanged from commit `2c616e691739775d5f83c77be22dc554280bdf85`. The separate check of 85 public theorems and the following replay results carry over on those identical sources.

- Lean's module replay checked 18 compiled modules. The export covered all 239 requested safe names in 50,366 records including dependencies. Two further declarations were covered only by module replay. The SHA-256 of the export is `bbaf0c734417b2456cd40342adbfa52603ac6a22e9bc67432f541eadefbce19e`.
- All seven export checks passed. The runs used Lean default and Lean paranoid in export mode, lean4lean in import mode, bundled NanoDa, con-leche and con-ron in verified mode, and standalone NanoDa 0.4.32. The two NanoDa runs use the same implementation. Standalone NanoDa checked 52,408 declarations with zero typechecking errors and one diagnostic when printing axioms.

## Comparison

From the Lean project directory, run the following with Comparator installed.

```sh
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

The [configuration](comparator.json) permits only the three standard axioms. Its theorem list contains only `Schottky.chains_threshold`. The [solution](RegistrySolution.lean) imports the proof. Comparator checks the Lean statement against this solution. Correspondence to the published theorem requires a separate reading.

The single-target comparison at `7ae73e694f147a9f7878c059baf415464b6116b6` passed in three configurations.

| Configuration | Checks that accepted the solution |
|---|---|
| Standard | Lean default |
| External | Standalone NanoDa 0.4.32 and Lean default |
| Paranoid | Lean paranoid, lean4lean (48,320 declarations), bundled NanoDa, con-leche and con-ron in verified mode (48,323 declarations each), and Lean default |

The external configuration uses a copy of `comparator.json` with `enable_nanoda` set to false and `external_kernels.nanoda` set to a one-element array containing the path of the standalone 0.4.32 binary. The two NanoDa configurations run the same implementation. Default and paranoid are two modes of Lean.

As a negative control, a separate copy of the statement negated the summability condition. That file compiled. Comparator rejected the resulting mismatch for `Schottky.chains_threshold` with exit status 1.
