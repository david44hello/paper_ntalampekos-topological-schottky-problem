# When families of tangent ellipses can be made round

Version 1.00 · December 10, 2026 · Dave Goel

This Lean formalization proves an explicit counterexample to Ntalampekos's topological Schottky problem. The regions are disjoint open ellipses arranged in parallel rows across a strip. A single homeomorphism of the sphere can turn their complement into a Schottky set exactly when the reciprocals of the row lengths have finite sum. Taking row lengths 2, 3, 4, … gives a family meeting all three proposed conditions whose complement cannot be made Schottky. Taking their squares gives a family that can. [Public paper](https://doi.org/10.5281/zenodo.24983270)

## Compared results

| Declaration | Checked statement |
|---|---|
| `Schottky.chains_threshold` | Both directions of the reciprocal-sum criterion for the full complementary set in the one-point compactification of the complex plane. |
| `Schottky.treeModulus_eq` | The rooted vertex modulus of the subdivided binary tree is the reciprocal of one plus the sum of the subdivision lengths divided by the numbers of branches at their depths. Weights can vary at every vertex. |
| `Schottky.compact_chain_obstruction` | For disjoint round cap images on the unit sphere, the vertex modulus of contact chains between disjoint compact sets is at most 16 divided by the square of their chordal separation. Empty endpoint sets are included. |

The supporting library verifies the Jordan frontiers, all contacts, absence of triple points, and nullity for the ellipse family. It constructs an explicit vertical order homeomorphism when the series converges. It also checks the cap packing estimate by spherical area and proves the zero-modulus criterion for the binary tree.

## Reproducing the checks

Use Lean 4.35.0 and the Mathlib revision pinned by the manifest. From the project directory, run:

```sh
./scripts/check.sh
lake comparator --config=comparator.json
```

The check script builds the proofs and verifies their axiom reports. The three placeholders in the independent statement file are intentional. The solution and supporting theorems use only Mathlib and Lean's standard foundations. The claim map records the precise scope of the paper results.
