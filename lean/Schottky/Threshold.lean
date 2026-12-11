/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.Necessity
public import Schottky.Sufficiency
public import Schottky.Components
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Schottky
open Set Filter Metric

/-- The harmonic-series threshold for roundability of the full residual set
of the parallel ellipse family of Theorem 1.1. Row zero represents paper row two. -/
theorem chains_threshold (N : ℕ → ℕ) (hN : ∀ k, 0 < N k)
    (hlim : Tendsto N atTop atTop) :
    TopologicallySchottky (⋃ i, rowRegionFamily N i)ᶜ ↔ Summable (fun k => 1 / (N k : ℝ)) := by
  rw [topologicallySchottky_row_iff (N := N)
    ⟨isOpen_rowRegion,isConnected_rowRegion,rowRegion_disjoint⟩ rowRegion_frontier_ne]
  exact ⟨chains_necessity hN hlim,chains_sufficiency N hN⟩

/-- The input conditions of Problem 3.15. The nullity clause covers every
continuous metric realization of the compactified plane, hence the chordal one. -/
structure ProblemConditions {I : Type} (U : I → Set Sphere) : Prop where
  openConnected : OpenConnectedFamily U
  jordan : ∀ i, ∃ e : Circle → Sphere, Topology.IsEmbedding e ∧ range e = frontier (U i)
  distinct : Pairwise fun i j => frontier (U i) ≠ frontier (U j)
  singletonContacts : Pairwise fun i j => (closure (U i) ∩ closure (U j)).Subsingleton
  noTriple : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → closure (U i) ∩ closure (U j) ∩ closure (U k) = ∅
  nullFamily : ∀ (Y : Type) [PseudoMetricSpace Y] (f : Sphere → Y), Continuous f →
    ∀ ε > (0:ℝ), {i | ε < diam (f '' U i)}.Finite

theorem row_conditions {N : ℕ → ℕ} (h : Tendsto N atTop atTop) :
    ProblemConditions (rowRegionFamily N) :=
  ⟨⟨isOpen_rowRegion,isConnected_rowRegion,rowRegion_disjoint⟩,rowRegion_jordan,
    rowRegion_frontier_ne,rowRegion_closure_subsingleton,fun _ _ _ => rowRegion_no_triple,
    fun _ _ _ hf _ he => rowRegion_image_diam_finite h hf he⟩

/-- Explicit negative answer to Problem 3.15 with all the input conditions. -/
theorem problem_315_negative :
    let U := rowRegionFamily (fun k => k+2)
    ProblemConditions U ∧ ¬TopologicallySchottky (⋃ i, U i)ᶜ := by
  let N := fun k : ℕ => k+2
  have ht : Tendsto N atTop atTop := tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨b,by
    intro n hn; dsimp [N]; omega⟩)
  refine ⟨row_conditions ht, fun h => Real.not_summable_one_div_natCast ?_⟩
  apply (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)) 2).mp
  exact (chains_threshold N (fun k => by dsimp [N]; omega) ht).mp h

/-- Quadratic row sizes give an explicit positive companion. -/
theorem quadratic_rows_roundable :
    TopologicallySchottky (⋃ i, rowRegionFamily (fun k => (k+2)^2) i)ᶜ := by
  apply (chains_threshold _ (fun k => by positivity) ?_).mpr
  · simpa only [Nat.cast_pow] using (summable_nat_add_iff
      (f := fun n : ℕ => 1/(n:ℝ)^2) 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  · apply Filter.tendsto_atTop.mpr
    intro b; filter_upwards [eventually_ge_atTop b] with k hk
    nlinarith
end Schottky
