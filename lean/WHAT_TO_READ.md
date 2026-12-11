# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements correspond to the frozen `v1.03`
manuscript (*Ntalampekos's (2026) topological Schottky problem has a negative answer*, Dave Goel,
December 8, 2026, 30 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `3` declarations in `comparator.json` are **100% unconditional**, checked with exact definition
matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Schottky.chains_threshold`** (**Theorem 1.1**, TeX lines `307–320`, proved in
   `Schottky/Threshold.lean` via `Schottky/Necessity.lean` and `Schottky/Sufficiency.lean`):
   - For the paper's explicit parallel-row open ellipse family on `OnePoint ℂ` indexed by
     `N : ℕ → ℕ` (`∀ k, 2 ≤ N k`), proves both directions
     `TopologicallySchottky (rowResidual N) ↔ Summable (fun k => (1 : ℝ) / N k)` over full sphere
     homeomorphisms (with round regions covering open disks, closed-disk exteriors containing `∞`,
     and halfplanes).
2. **`Schottky.treeModulus_eq`** (**Theorem 1.2**, Step 1, TeX lines `323–331` & `477–486`, proved
   in `Schottky/Tree.lean`):
   - For arbitrary subdivision lengths `L : ℕ → ℕ`, proves the exact rooted vertex modulus identity
     `treeModulus L = (1 + treeSeries L)⁻¹` in `ℝ≥0∞`.
3. **`Schottky.compact_chain_obstruction`** (**Theorem 1.5(a)**, TeX lines `345–355` & `830–840`,
   proved in `Schottky/ChainModulus.lean` via `Schottky/Caps.lean`):
   - For pairwise disjoint open round spherical caps on the chordal unit 2-sphere `CapSphere ⊂ ℝ³`,
     proves `chainVertexModulus (contactChains U E F) ≤ 16 / d ^ 2 ∧ 16 / d ^ 2 < ⊤` for any
     disjoint compact sets `E, F` with chordal image separation `d` (including empty endpoint sets).

## 2. Supporting Unconditional Modules (`Schottky/`, `72` Additional Audited Declarations)

All `75` audited declarations in `PrintAxioms.lean` (`3` compared targets + `72` supporting
theorems and proof-bearing definitions across `17` modules under `lean/Schottky/`) are 100%
unconditional:

- **Problem 3.15 negative & positive instances (`Schottky/Threshold.lean`, `RowGeometry.lean`,
  `Components.lean`):** `problem_315_negative` (linear rows `N k = k + 2` satisfy all proposed
  hypotheses yet are not topologically Schottky), `quadratic_rows_roundable`, `row_conditions`,
  `rowRegion_contact_iff`, and **Lemma 2.1** (`component_bijection`, `image_iInter_closures`,
  `componentContactGraphIso`).
- **Subdivided binary tree graph walks (`Schottky/TreePaths.lean`, `TreeExamples.lean`):**
  `treeSimpleRayModulus_exact`, `treeSimpleRayModulus_zero_iff`, `binary_tree_modulus` (`= 1/2`),
  and `dyadic_subdivision_parabolic`.
- **Spherical cap packing & complement input (`Schottky/Caps.lean`, `CapComponents.lean`):**
  `pi_mul_sq_diam_cap_le_four_mul_area`, `tsum_sq_diam_caps_le`, and
  `compact_chain_obstruction_of_compl`.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv` and `AUDIT_NOTES.md`:
- Circle-packing characterization and arbitrary topological binary-tree realizations in
  **Theorem 1.2** (Steps 2–3);
- **Theorem 1.3** (non-Schottky topological gasket), **Proposition 1.4** (finite hexagonal
  cylinders in a ring), **Theorem 1.5(b)** (countable accumulation obstruction),
  **Theorems 1.6–1.9** (finitely-ended triangulations/gaskets, countable-vs.-Cantor end-space
  dichotomy, generalized Whyburn theorem for finite contact clusters, infinite contact flowers),
  and **Proposition A.1** (Rodin–Sullivan Ring Lemma).

## 4. Verification

See `scripts/check.sh`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, and `AUDIT_NOTES.md`. Pending
independent cold verification receipts (`scripts/check.sh`, `PrintAxioms.lean`, independent
`leanchecker` `.olean` replay, and sandboxed `bwrap` `lake comparator` across all kernels).
