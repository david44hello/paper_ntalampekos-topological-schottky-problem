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
     `N : ℕ → ℕ` (`∀ k, 0 < N k` and `Tendsto N atTop atTop`), proves both directions
     `TopologicallySchottky (⋃ i, rowRegionFamily N i)ᶜ ↔ Summable (fun k => (1 : ℝ) / N k)` over
     full sphere homeomorphisms (with round regions covering open disks, closed-disk exteriors
     containing `∞`, and halfplanes).
2. **`Schottky.treeModulus_eq`** (**Theorem 1.2**, Step 1, TeX lines `323–331` & `477–486`, proved
   in `Schottky/Tree.lean`):
   - For arbitrary positive subdivision lengths `L : ℕ → ℕ` (`∀ k, 0 < L k`), proves the exact
     rooted vertex modulus identity `treeModulus L = (1 + treeSeries L)⁻¹` in `ℝ≥0∞`.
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

Independently verified from a cold clone of the frozen bundle (`2c616e691739775d5f83c77be22dc554280bdf85`,
tree `0dcece991172c8a8ef2e34b3fe9810092b3b6ca0`; all `34` remaining files including all `20` `.lean`
files, `comparator.json`, `CLAIM_MAP.tsv`, and scripts carry over byte-identically) on Lean `v4.35.0`
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`):

- **Cold `bash scripts/check.sh`:** `Build completed successfully` (`3,812` / `2,485` / `3,799` jobs),
  **`0` errors and `0` warnings** across all `18` zero-sorry proof modules (`3` deliberate
  statement-side `sorry` placeholders confined to `RegistryChallenge.lean`);
  `FROZEN_STATEMENTS_SHA256SUMS` `2/2 OK`; `Verified 75 named axiom reports, including all 3
  compared declarations`; clean git working tree.
- **Full Public Axiom Probe:** All `85/85` public `Schottky.*` theorems depend strictly on
  `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `native_decide`).
- **Whole-Library Kernel Replay (`7/7` kernels):**
  - `leanchecker` `.olean` replay: `18/18` proof modules accepted (`318 s`, peak RSS `3.3 GB`).
  - `leanexport`: `239/239` safe names (`missing=0`, `2` skipped unsafe/partial native-replay-only),
    `50,366` declaration records (`339,045,590` bytes, SHA-256
    `bbaf0c734417b2456cd40342adbfa52603ac6a22e9bc67432f541eadefbce19e`), axioms strictly
    `[propext, Quot.sound, Classical.choice]`.
  - Accepted by all `6/6` bundled export checkers (`leanchecker --from-export`,
    `leanchecker-paranoid --from-export`, `lean4lean --import` `50,363` decls, bundled `nanoda`
    `52,408` decls, `con-leche --verified` `50,366` decls, `con-ron --verified` `50,366` decls)
    plus standalone **`nanoda 0.4.32`** (`52,408` decls, `0` typechecker errors).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS, `7/7` kernels across all `3` targets,
  `"definition_names": []`):**
  1. Standard (`Lean default`): `Your solution is okay!`;
  2. External standalone `nanoda 0.4.32` (7th kernel): `Your solution is okay!`;
  3. `--paranoid` (all `6/6` bundled kernels: `Lean paranoid`, `lean4lean` `50,098` decls, bundled
     `nanoda`, `con-leche --verified` `50,101` decls, `con-ron --verified` `50,101` decls,
     `Lean default`): `Your solution is okay!`;
  4. Negative-control mutation (`(hL : ∀ k, 0 < L k)` -> `(hL : ∀ k, 1 < L k)` in
     `Schottky.treeModulus_eq`): rejected (`exit 1`).
