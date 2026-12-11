# Counterexample and Vertex-Modulus Thresholds for Ntalampekos's Topological Schottky Problem — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.03 (December 8, 2026)  
**Paper:** *Ntalampekos's (2026) topological Schottky problem has a negative answer* (30 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24983270 (v1.03: https://doi.org/10.5281/zenodo.24983271)  
**Hexagon:** https://hexagonmath.org/2612.00831

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the exact harmonic-series
threshold disproving Ntalampekos's Problem 3.15 (**Theorem 1.1**), the exact combinatorial
subdivided binary-tree vertex modulus (**Theorem 1.2**, Step 1), and the constant-16 compact
contact-chain obstruction (**Theorem 1.5(a)**) from *Ntalampekos's (2026) topological Schottky
problem has a negative answer* (`v1.03`):

- **Three standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 144
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 3 deliberate
  statement-side `sorry` placeholders):**
  1. `Schottky.chains_threshold` (**Theorem 1.1**): for the explicit parallel-row open ellipse
     family on `OnePoint ℂ` indexed by positive row sizes `N : ℕ → ℕ` (`∀ k, 0 < N k` and
     `Filter.Tendsto N Filter.atTop Filter.atTop`), proves both directions of the exact equivalence
     `TopologicallySchottky (⋃ i, rowRegionFamily N i)ᶜ ↔ Summable (fun k => 1 / (N k : ℝ))`
     (including open disks, closed-disk exteriors with `∞`, and halfplanes as round disks, and full
     sphere homeomorphisms).
  2. `Schottky.treeModulus_eq` (**Theorem 1.2**, combinatorial part): for arbitrary positive
     subdivision lengths `L : ℕ → ℕ` (`∀ k, 0 < L k`), proves the exact rooted vertex modulus
     identity `treeModulus L = (1 + treeSeries L)⁻¹` in `ℝ≥0∞`.
  3. `Schottky.compact_chain_obstruction` (**Theorem 1.5(a)**): for pairwise disjoint open round
     spherical caps on the unit 2-sphere `CapSphere ⊂ ℝ³` with chordal metric, proves the exact
     constant-16 finite contact-chain vertex-modulus bound
     `chainVertexModulus (contactChains U E F) ≤ 16 / d ^ 2` (and `< ⊤`) for any disjoint compact
     sets `E, F` with chordal image separation `d` (including empty endpoint sets).
- **Supporting unconditional modules (`lean/Schottky/`, `72` additional audited declarations = `75`
  total in `lean/PrintAxioms.lean`):**
  - Explicit negative Problem 3.15 witness (`problem_315_negative`, linear rows `N k = k + 2`) and
    roundable positive witness (`quadratic_rows_roundable`, quadratic rows);
  - Full topological verification of the ellipse family (`row_conditions`, `rowRegion_contact_iff`:
    open Jordan regions, pairwise disjointness, finite path contacts, no triple contacts, and
    nullity in every continuous metric realization) and **Lemma 2.1** (`component_bijection`,
    `image_iInter_closures`, `componentContactGraphIso`);
  - Ordinary infinite simple-ray tree modulus (`treeSimpleRayModulus_exact`,
    `treeSimpleRayModulus_zero_iff`, `binary_tree_modulus = 1/2`), spherical cap area bound
    (`pi_mul_sq_diam_cap_le_four_mul_area`, `tsum_sq_diam_caps_le`), and complement-level
    homeomorphism derivation (`compact_chain_obstruction_of_compl`).

All proof modules build with **zero errors, zero `sorry`, zero custom Lean axioms, and zero
`native_decide`**, depending strictly on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator
scaffolding containing strictly the `3` deliberate `sorry` placeholders.

**Not formalized in Lean:** Circle-packing equivalence and arbitrary topological binary-tree
realizations in **Theorem 1.2** (Steps 2–3), **Theorem 1.3** (non-Schottky topological gasket),
**Proposition 1.4** (finite hexagonal cylinders in a ring), **Theorem 1.5(b)** (countable
accumulation obstruction), **Theorems 1.6–1.9** (finitely-ended triangulations/gaskets,
countable-vs.-Cantor end-space dichotomy, generalized Whyburn theorem for finite contact clusters,
and infinite contact flowers), and **Proposition A.1** (Rodin–Sullivan Ring Lemma).

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Schottky/`), standalone Palomar challenge and solution
  (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`,
  `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, and verification script
  (`scripts/check.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
