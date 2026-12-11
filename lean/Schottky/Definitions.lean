/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.Pi
@[expose] public section
noncomputable section
namespace Schottky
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
def RowRoundable (N : ℕ → ℕ) : Prop :=
  ∃ f : Sphere ≃ₜ Sphere, ∀ k (j : Fin (N k)), Round (f '' lifted (ellipse N k j))

/-- The unit sphere with the chordal distance induced by Euclidean three-space. -/
abbrev CapSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A nondegenerate open round cap, specified by a unit axis and a latitude. -/
def IsSphericalCap (B : Set CapSphere) : Prop :=
  ∃ n : CapSphere, ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
    B = {x : CapSphere | t < inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))}

open scoped ENNReal

/-- The root is `none`. A non-root vertex specifies a destination word and a
phase on its incoming subdivided edge, including the destination itself. -/
abbrev TreeVertex (L : ℕ → ℕ) :=
  Option (Σ k : ℕ, (Fin (k + 1) → Bool) × Fin (L k))

/-- The root and then every phase of the unique prefix chosen by the branch. -/
def treeRayLength (L : ℕ → ℕ) (m : TreeVertex L → ℝ≥0∞) (b : ℕ → Bool) : ℝ≥0∞ :=
  m none + ∑' k, ∑ i : Fin (L k), m (some ⟨k, (fun j => b j.val), i⟩)

def TreeAdmissible (L : ℕ → ℕ) (m : TreeVertex L → ℝ≥0∞) : Prop :=
  ∀ b : ℕ → Bool, 1 ≤ treeRayLength L m b

def treeEnergy (L : ℕ → ℕ) (m : TreeVertex L → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' v, m v ^ 2

def treeModulus (L : ℕ → ℕ) : ℝ≥0∞ :=
  ⨅ (m : TreeVertex L → ℝ≥0∞) (_ : TreeAdmissible L m), treeEnergy L m

def TreeVELParabolic (L : ℕ → ℕ) : Prop := treeModulus L = 0

def treeSeries (L : ℕ → ℕ) : ℝ≥0∞ :=
  ∑' k, (L k : ℝ≥0∞) / 2 ^ (k + 1)

end Schottky
