/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The reciprocal-sum criterion for parallel rows of open ellipses

The row sizes are positive and tend to infinity. A single homeomorphism of the
sphere sends the residual set onto a Schottky set exactly when the reciprocals
are summable. This comparison treats the equivalence in Theorem 1.1.
-/

@[expose] public section
noncomputable section
namespace Schottky
open Set
abbrev Sphere := OnePoint ℂ
def levelY (k : ℕ) : ℝ := 1 / ((k : ℝ)+2)
def halfHeight (k : ℕ) : ℝ := 1 / (4*((k : ℝ)+2)*((k : ℝ)+3))
def halfWidth (N : ℕ → ℕ) (k : ℕ) : ℝ := 1 / (2*(N k : ℝ))
def centerX (N : ℕ → ℕ) (k j : ℕ) : ℝ := (2*(j : ℝ)+1)*halfWidth N k
def ellipse (N : ℕ → ℕ) (k j : ℕ) : Set ℂ := {z |
  ((z.re-centerX N k j)/halfWidth N k)^2 + ((z.im-levelY k)/halfHeight k)^2 < 1}
def lifted (u : Set ℂ) : Set Sphere := ((↑) : ℂ → Sphere) '' u
/-- Open generalized disks in the stereographic plane, including the two
types containing or touching infinity. -/
def Round (D : Set Sphere) : Prop :=
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = lifted (Metric.ball c r)) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = (lifted (Metric.closedBall c r))ᶜ) ∨
  (∃ b : ℂ, ∃ d : ℝ, b ≠ 0 ∧ D = lifted {z | d < (star b*z).re})
/-- A Schottky set is the complement of disjoint round disks with distinct boundaries. -/
def IsSchottkySet (T : Set Sphere) : Prop :=
  ∃ (J : Type) (B : J → Set Sphere),
    (∀ j, Round (B j)) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    Pairwise (fun i j => frontier (B i) ≠ frontier (B j)) ∧
    T = (⋃ j, B j)ᶜ

/-- Ambient sphere-homeomorphic equivalence to a Schottky set. -/
def TopologicallySchottky (S : Set Sphere) : Prop :=
  ∃ f : Sphere ≃ₜ Sphere, IsSchottkySet (f '' S)


/-- The lifted ellipses indexed by the row and its finite column type. -/
def rowRegionFamily (N : ℕ → ℕ) (i : Σ k, Fin (N k)) : Set Sphere :=
  lifted (ellipse N i.1 i.2)

set_option linter.unusedVariables false in
/-- The harmonic-series threshold for roundability of the full residual set
of the parallel ellipse family of Theorem 1.1. Row zero represents paper row two. -/
theorem chains_threshold (N : ℕ → ℕ) (hN : ∀ k, 0 < N k)
    (hlim : Filter.Tendsto N Filter.atTop Filter.atTop) :
    TopologicallySchottky (⋃ i, rowRegionFamily N i)ᶜ ↔ Summable (fun k => 1 / (N k : ℝ)) := by
  sorry
end Schottky
